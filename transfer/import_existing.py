#!/usr/bin/env python3
"""Verify the frozen Azumakagami files and import them as GitHub-signed commits."""

import argparse
import base64
import binascii
from dataclasses import dataclass
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
import tarfile
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import HTTPRedirectHandler, ProxyHandler, Request, build_opener
import zipfile


SOURCES = {
    "body": ("djnaoyaman/kuranpo", "8aea1262be1eadf8b62b1d419e5da753c46dee89"),
    "art": (
        "djnaoyaman/kuranpo-azumakagami-images",
        "86bae8edbf076a6e5c2e615c90ec2d01b1eedb50",
    ),
}
# Counts, byte totals and SHA-256 digests of the canonical frozen path maps.
FROZEN = {
    "djnaoyaman/azumakagami": (
        2151, 40701994,
        "b4d7dc8bac28dcd82647242710dee2b73d6640d11bec79a33a1a7c0001a9b2d1",
    ),
    "djnaoyaman/azumakagami-images-01": (
        2063, 786817374,
        "bc1d945a339d0334a944019cadb749ce571aac76da7355c51d0bcb262c7c3bd6",
    ),
    "djnaoyaman/azumakagami-images-02": (
        1987, 725168873,
        "df07bf347a41396f9926784c30890405225a4bbf64c73d6eb7501a74dd2d6fcf",
    ),
    "djnaoyaman/azumakagami-images-03": (
        135, 49365786,
        "c5dfc31240bb25f42cee68c9a1725f9b7ee884c5724a9a9abe21337b1c8cd7f3",
    ),
}
CONTROL_BRANCH = "migration-control"
IMPORT_BRANCH = "import-existing-20270101"
IMPORT_REF = f"refs/heads/{IMPORT_BRANCH}"
MAX_REQUEST_BYTES = 8 * 1024 * 1024
MAX_COMMIT_FILES = 80
MIN_MUTATION_INTERVAL = 4
BUFFER_SIZE = 1024 * 1024
API_URL = "https://api.github.com/graphql"
COMMIT_FIELDS = """
    oid
    tree { oid }
    parents(first: 1) { totalCount nodes { oid } }
"""
REF_QUERY = """
query ImportBranch($owner: String!, $name: String!, $ref: String!) {
  repository(owner: $owner, name: $name) {
    nameWithOwner
    ref(qualifiedName: $ref) {
      name
      prefix
      target { ... on Commit { %s } }
    }
  }
}
""" % COMMIT_FIELDS
COMMIT_MUTATION = """
mutation ImportBatch($input: CreateCommitOnBranchInput!) {
  createCommitOnBranch(input: $input) {
    commit {
      %s
      signature { isValid state wasSignedByGitHub }
    }
  }
}
""" % COMMIT_FIELDS


class ImportFailure(Exception):
    """An import condition failed. Messages contain no server payloads or secrets."""


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


# Construct independent requests with no ambient credentials, proxies or redirects.
OPENER = build_opener(ProxyHandler({}), NoRedirect())


@dataclass(frozen=True)
class FileSpec:
    path: str
    size: int
    sha256: str
    blob: str


@dataclass(frozen=True)
class Entry:
    file: FileSpec
    origin: str
    source: str


@dataclass(frozen=True)
class Chunk:
    path: str
    size: int
    sha256: str


@dataclass(frozen=True)
class Overlay:
    format: str
    size: int
    sha256: str
    chunks: tuple


@dataclass(frozen=True)
class Plan:
    repository: str
    base_sha: str
    readme: FileSpec
    entries: tuple
    overlay: Overlay | None


def require(condition, message):
    if not condition:
        raise ImportFailure(message)


def fields(value, expected, label):
    require(isinstance(value, dict) and value.keys() == set(expected), f"Invalid {label}")
    return value


def relative_path(value):
    require(isinstance(value, str) and bool(value), "Missing file path")
    require(
        not any(ord(char) < 32 or 127 <= ord(char) <= 159 for char in value)
        and "\\" not in value
        and all(part and part not in (".", "..") and part.casefold() != ".git"
                for part in value.split("/")),
        "Unsafe relative path",
    )
    try:
        value.encode("utf-8")
    except UnicodeEncodeError:
        raise ImportFailure("File path is not valid UTF-8") from None
    return value


def hash_value(value, length, label):
    require(isinstance(value, str) and re.fullmatch(f"[0-9a-f]{{{length}}}", value),
            f"Invalid {label}")
    return value


def byte_count(value):
    require(type(value) is int and value >= 0, "Invalid file size")
    return value


def parse_file(value):
    return FileSpec(
        relative_path(value["path"]),
        byte_count(value["size"]),
        hash_value(value["sha256"], 64, "file SHA-256"),
        hash_value(value["blob"], 40, "Git blob OID"),
    )


def json_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def parse_plan(path):
    open_plan = gzip.open if path.suffix == ".gz" else open
    with open_plan(path, "rt", encoding="utf-8") as stream:
        raw = json.load(stream, object_pairs_hook=json_object)
    require(isinstance(raw, dict), "Invalid plan")
    expected_keys = {"version", "repository", "base_sha", "readme", "files"}
    require(expected_keys <= raw.keys() <= expected_keys | {"overlay"}, "Invalid plan fields")
    require(type(raw["version"]) is int and raw["version"] == 1, "Unsupported plan version")
    repository = raw["repository"]
    require(isinstance(repository, str) and repository in FROZEN, "Unauthorized destination")
    base_sha = hash_value(raw["base_sha"], 40, "initial commit OID")
    readme = parse_file(fields(raw["readme"], ("path", "size", "sha256", "blob"), "README"))
    require(readme.path == "README.md", "Unexpected initial README path")
    require(isinstance(raw["files"], list), "Invalid file manifest")

    entries = []
    manifest = {}
    sources = {}
    for item in raw["files"]:
        fields(item, ("path", "size", "sha256", "blob", "source"), "file entry")
        file = parse_file(item)
        require(file.path != readme.path and file.path not in manifest,
                "Duplicate destination path")
        manifest[file.path] = [file.size, file.sha256, file.blob]
        source = fields(item["source"], ("origin", "path"), "file source")
        origin = source["origin"]
        require(isinstance(origin, str) and origin in (*SOURCES, "overlay"),
                "Unauthorized source origin")
        source_path = relative_path(source["path"])
        key = (origin, source_path)
        expected = (file.size, file.sha256, file.blob)
        require(sources.setdefault(key, expected) == expected, "Conflicting source hashes")
        entries.append(Entry(file, origin, source_path))

    canonical = json.dumps(manifest, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    identity = (len(entries), sum(file[0] for file in manifest.values()),
                hashlib.sha256(canonical.encode("utf-8")).hexdigest())
    require(identity == FROZEN[repository], "Plan differs from the frozen repository manifest")

    overlay = None
    value = raw.get("overlay")
    needs_overlay = any(entry.origin == "overlay" for entry in entries)
    require((value is not None) == needs_overlay, "Overlay presence differs from the file manifest")
    if needs_overlay:
        fields(value, ("format", "size", "sha256", "chunks"), "overlay")
        require(value["format"] in ("tar.gz", "zip"), "Unsupported overlay format")
        require(isinstance(value["chunks"], list) and value["chunks"], "Missing overlay chunks")
        chunks = []
        paths = set()
        for item in value["chunks"]:
            fields(item, ("path", "size", "sha256"), "overlay chunk")
            chunk = Chunk(relative_path(item["path"]), byte_count(item["size"]),
                          hash_value(item["sha256"], 64, "overlay chunk SHA-256"))
            require(chunk.path not in paths and chunk.size > 0, "Invalid overlay chunk")
            paths.add(chunk.path)
            chunks.append(chunk)
        overlay = Overlay(value["format"], byte_count(value["size"]),
                          hash_value(value["sha256"], 64, "overlay SHA-256"), tuple(chunks))
        require(sum(chunk.size for chunk in chunks) == overlay.size, "Overlay size differs from chunks")

    return Plan(repository, base_sha, readme, tuple(sorted(entries, key=lambda x: x.file.path)),
                overlay)


def verified_bytes(stream, spec, target=None):
    sha256 = hashlib.sha256()
    blob = hashlib.sha1(f"blob {spec.size}\0".encode("ascii"))
    remaining = spec.size
    blocks = []
    while remaining:
        block = stream.read(min(remaining, BUFFER_SIZE))
        require(bool(block), f"Unexpected size for {spec.path}")
        sha256.update(block)
        blob.update(block)
        remaining -= len(block)
        if target is None:
            blocks.append(block)
        else:
            target.write(block)
    require(not stream.read(1), f"Unexpected size for {spec.path}")
    require(sha256.hexdigest() == spec.sha256 and blob.hexdigest() == spec.blob,
            f"Content digest differs for {spec.path}")
    return b"".join(blocks) if target is None else None


def store_member(stream, size, name, expected, selected, scratch):
    require(name not in selected, f"Duplicate archive member for {name}")
    spec = expected[name]
    require(size == spec.size, f"Unexpected archive size for {spec.path}")
    target = scratch / str(len(selected))
    with target.open("xb") as output:
        verified_bytes(stream, spec, output)
    selected[name] = target


def allowed_directories(expected):
    return {str(parent) for name in expected for parent in Path(name).parents if str(parent) != "."}


def read_tar(stream, expected, scratch, *, root=None):
    selected = {}
    overlay_dirs = allowed_directories(expected) if root is None else set()
    with tarfile.open(fileobj=stream, mode="r|gz") as archive:
        for member in archive:
            name = member.name
            if root is not None:
                if name == root and member.isdir():
                    continue
                require(name.startswith(f"{root}/"), "Unexpected public archive root")
                name = name[len(root) + 1:]
                if name not in expected:
                    continue
            else:
                relative_path(name)
                if member.isdir() and name in overlay_dirs:
                    continue
                require(name in expected, f"Unexpected overlay member {name}")
            require(member.type in (tarfile.REGTYPE, tarfile.AREGTYPE) and member.sparse is None,
                    f"Archive member is not an ordinary file for {name}")
            with archive.extractfile(member) as source:
                store_member(source, member.size, name, expected, selected, scratch)
    require(selected.keys() == expected.keys(), "Archive is missing a required file")
    return selected


def read_zip(path, expected, scratch):
    selected = {}
    overlay_dirs = allowed_directories(expected)
    with zipfile.ZipFile(path) as archive:
        for member in archive.infolist():
            name = relative_path(member.filename.removesuffix("/"))
            require(member.orig_filename == member.filename, "Ambiguous ZIP entry name")
            mode = (member.external_attr >> 16) & 0xFFFF
            if member.is_dir() and name in overlay_dirs:
                require(stat.S_IFMT(mode) in (0, stat.S_IFDIR), "Invalid ZIP directory")
                continue
            require(not member.is_dir() and name in expected, f"Unexpected overlay member {name}")
            require(stat.S_IFMT(mode) in (0, stat.S_IFREG), f"Invalid ZIP file for {name}")
            with archive.open(member) as source:
                store_member(source, member.file_size, name, expected, selected, scratch)
    require(selected.keys() == expected.keys(), "Overlay is missing a required file")
    return selected


def open_public_archive(origin):
    repository, commit = SOURCES[origin]
    url = f"https://codeload.github.com/{repository}/tar.gz/{commit}"
    root = f"{repository.rsplit('/', 1)[1]}-{commit}"
    request = Request(url, headers={"User-Agent": "Azumakagami-verified-import"})
    try:
        response = OPENER.open(request, timeout=180)
    except HTTPError as exc:
        raise ImportFailure(f"Public {origin} archive returned HTTP {exc.code}") from None
    except (OSError, URLError):
        raise ImportFailure(f"Public {origin} archive is unavailable") from None
    if response.status != 200 or response.geturl() != url:
        response.close()
        raise ImportFailure(f"Unexpected public {origin} archive response")
    return response, root


def read_overlay(overlay, plan_directory, expected, scratch):
    overlay_path = scratch / "overlay"
    digest = hashlib.sha256()
    with overlay_path.open("xb") as output:
        for chunk in overlay.chunks:
            path = plan_directory / chunk.path
            require(path.resolve(strict=True) == path and path.is_file(),
                    "Overlay chunk is not an ordinary local file")
            max_bytes = 8 * ((chunk.size + 2) // 3) + 2048
            with path.open("rb") as stream:
                encoded = stream.read(max_bytes + 1)
            require(len(encoded) <= max_bytes, "Oversize overlay chunk encoding")
            try:
                decoded = base64.b64decode(b"".join(encoded.split()), validate=True)
            except binascii.Error:
                raise ImportFailure("Invalid overlay chunk encoding") from None
            require(len(decoded) == chunk.size and hashlib.sha256(decoded).hexdigest() == chunk.sha256,
                    "Overlay chunk digest or size differs")
            digest.update(decoded)
            output.write(decoded)
    require(overlay_path.stat().st_size == overlay.size and digest.hexdigest() == overlay.sha256,
            "Combined overlay digest or size differs")
    if overlay.format == "zip":
        return read_zip(overlay_path, expected, scratch)
    with overlay_path.open("rb") as archive:
        return read_tar(archive, expected, scratch)


def stage_files(plan, plan_directory, scratch):
    by_source = {}
    for entry in plan.entries:
        by_source.setdefault(entry.origin, {})[entry.source] = entry.file

    staged = {}
    for origin, expected in by_source.items():
        target = scratch / origin
        target.mkdir()
        if origin == "overlay":
            selected = read_overlay(plan.overlay, plan_directory, expected, target)
        else:
            print(f"Verifying {len(expected)} files from the pinned public {origin} archive.", flush=True)
            response, root = open_public_archive(origin)
            with response:
                selected = read_tar(response, expected, target, root=root)
        staged[origin] = selected
    return [(entry.file, staged[entry.origin][entry.source]) for entry in plan.entries]


def git_tree_oid(files):
    root = {}
    for file in files:
        parts = file.path.split("/")
        directory = root
        for part in parts[:-1]:
            child = directory.setdefault(part, {})
            require(isinstance(child, dict), "Git tree has a file/directory collision")
            directory = child
        require(parts[-1] not in directory, "Git tree has a duplicate path")
        directory[parts[-1]] = file.blob

    def hash_tree(directory):
        entries = []
        for name, item in directory.items():
            raw_name = name.encode("utf-8")
            if isinstance(item, dict):
                entries.append((raw_name + b"/", b"40000 " + raw_name, hash_tree(item)))
            else:
                entries.append((raw_name, b"100644 " + raw_name, bytes.fromhex(item)))
        body = b"".join(name + b"\0" + oid for _, name, oid in sorted(entries))
        return hashlib.sha1(f"tree {len(body)}\0".encode("ascii") + body).digest()

    return hash_tree(root).hex()


def github_context(repository):
    require(os.environ.get("GITHUB_ACTIONS") == "true", "Import requires GitHub Actions")
    require(os.environ.get("GITHUB_REPOSITORY") == repository, "GitHub Actions repository differs")
    require(os.environ.get("GITHUB_REF") == f"refs/heads/{CONTROL_BRANCH}",
            "Import requires the migration-control branch")
    require(os.environ.get("GITHUB_EVENT_NAME") in ("push", "workflow_dispatch"),
            "Unexpected migration workflow event")
    require(os.environ.get("GITHUB_SERVER_URL") == "https://github.com"
            and os.environ.get("GITHUB_API_URL") == "https://api.github.com",
            "Import requires GitHub.com")
    token = os.environ.get("GITHUB_TOKEN", "")
    require(bool(token), "GITHUB_TOKEN is missing")
    return token


def json_payload(query, variables):
    return json.dumps({"query": query, "variables": variables},
                      ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def commit_variables(repository, head, message, additions):
    return {"input": {
        "branch": {"repositoryNameWithOwner": repository, "branchName": IMPORT_BRANCH},
        "expectedHeadOid": head,
        "message": {"headline": message},
        "fileChanges": {"additions": additions},
    }}


def commit_batches(staged):
    # Reserve room for the fixed mutation, its variables and its longest headline.
    overhead = len(json_payload(COMMIT_MUTATION, commit_variables(
        max(FROZEN, key=len), "0" * 40, "Import frozen Azumakagami files (999999/999999)", [],
    )))
    batches = []
    batch = []
    size = overhead
    for spec, path in staged:
        addition_size = len(json.dumps({"path": spec.path, "contents": ""}, ensure_ascii=False,
                                       separators=(",", ":")).encode("utf-8"))
        addition_size += 4 * ((spec.size + 2) // 3) + 1
        require(overhead + addition_size <= MAX_REQUEST_BYTES,
                f"File exceeds the mutation limit for {spec.path}")
        if len(batch) == MAX_COMMIT_FILES or size + addition_size > MAX_REQUEST_BYTES:
            batches.append(batch)
            batch = []
            size = overhead
        batch.append((spec, path))
        size += addition_size
    if batch:
        batches.append(batch)
    return batches


def send_graphql(token, payload, *, mutation=False):
    require(len(payload) <= MAX_REQUEST_BYTES, "GraphQL request exceeds the size limit")
    action = (
        "Commit mutation outcome is unverified. Stop and inspect the import branch"
        if mutation else "GitHub branch verification failed"
    )
    request = Request(API_URL, data=payload, headers={
        "Authorization": f"Bearer {token}",
        "Content-Type": "application/json",
        "Accept": "application/json",
        "User-Agent": "Azumakagami-verified-import",
    }, method="POST")
    try:
        with OPENER.open(request, timeout=120) as response:
            require(response.status == 200 and response.geturl() == API_URL, action)
            remaining = response.headers.get("X-RateLimit-Remaining")
            require(remaining is None or (remaining.isascii() and remaining.isdecimal()),
                    f"{action}. Invalid rate limit header")
            result = json.loads(response.read(2 * BUFFER_SIZE + 1))
    except HTTPError as exc:
        raise ImportFailure(f"{action}. HTTP {exc.code}.") from None
    except (OSError, URLError, ValueError):
        raise ImportFailure(f"{action}. Invalid or interrupted response.") from None
    require(isinstance(result, dict) and "errors" not in result
            and isinstance(result.get("data"), dict), f"{action}. GraphQL returned an error.")
    return result["data"], int(remaining) if remaining is not None else None


def read_branch(token, repository):
    owner, name = repository.split("/")
    result, remaining = send_graphql(token, json_payload(REF_QUERY, {
        "owner": owner, "name": name, "ref": IMPORT_REF,
    }))
    remote = result.get("repository")
    require(isinstance(remote, dict) and remote.get("nameWithOwner") == repository,
            "Destination repository did not match")
    ref = remote.get("ref")
    require(isinstance(ref, dict) and ref.get("name") == IMPORT_BRANCH
            and ref.get("prefix") == "refs/heads/" and isinstance(ref.get("target"), dict),
            "Prepared import branch was not found")
    return ref["target"], remaining


def commit_tree(commit):
    tree = commit.get("tree")
    require(isinstance(tree, dict), "GitHub did not return a commit tree")
    return hash_value(tree.get("oid"), 40, "commit tree OID")


def require_parents(commit, expected):
    parents = commit.get("parents")
    require(isinstance(parents, dict) and type(parents.get("totalCount")) is int
            and parents["totalCount"] == len(expected)
            and parents.get("nodes") == [{"oid": oid} for oid in expected],
            "Unexpected GitHub commit ancestry")


def run_import(plan, token, batches, final_tree):
    original_tree = git_tree_oid([plan.readme])
    branch, remaining = read_branch(token, plan.repository)
    require(branch.get("oid") == plan.base_sha and commit_tree(branch) == original_tree,
            "Prepared import branch is not at the exact README base commit")
    require_parents(branch, [])

    head = plan.base_sha
    files = [plan.readme]
    previous_mutation = None
    for index, batch in enumerate(batches, 1):
        require(remaining is None or remaining >= 2, "GitHub reports insufficient API budget")
        additions = []
        for spec, path in batch:
            with path.open("rb") as stream:
                data = verified_bytes(stream, spec)
            additions.append({"path": spec.path, "contents": base64.b64encode(data).decode("ascii")})
            files.append(spec)
        expected_tree = git_tree_oid(files)
        message = f"Import frozen Azumakagami files ({index}/{len(batches)})"
        payload = json_payload(COMMIT_MUTATION, commit_variables(plan.repository, head, message, additions))
        if previous_mutation is not None:
            time.sleep(max(0, MIN_MUTATION_INTERVAL - (time.monotonic() - previous_mutation)))
        previous_mutation = time.monotonic()
        print(f"Submitting batch {index}/{len(batches)} ({len(batch)} files).", flush=True)
        result, remaining = send_graphql(token, payload, mutation=True)
        container = result.get("createCommitOnBranch")
        commit = container.get("commit") if isinstance(container, dict) else None
        try:
            require(isinstance(commit, dict), "GitHub did not return the new commit")
            new_head = hash_value(commit.get("oid"), 40, "new commit OID")
            require(new_head != head, "GitHub returned the previous commit")
            require_parents(commit, [head])
            signature = commit.get("signature")
            require(isinstance(signature, dict) and signature.get("isValid") is True
                    and signature.get("state") == "VALID" and signature.get("wasSignedByGitHub") is True,
                    "GitHub commit signature did not meet all requirements")
            require(commit_tree(commit) == expected_tree, "GitHub commit tree differs from the manifest")
        except ImportFailure as exc:
            raise ImportFailure(f"Stopped after batch {index}. {exc}. Inspect the import branch.") from None
        head = new_head
        print(f"Verified signed commit {head}.", flush=True)

    branch, _ = read_branch(token, plan.repository)
    require(branch.get("oid") == head and commit_tree(branch) == final_tree,
            "Final import branch head or tree differs from the verified result")
    print(f"Verified {IMPORT_REF} at {head} with tree {final_tree}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path, help="Plan JSON or gzip-compressed plan JSON")
    parser.add_argument("--verify-only", action="store_true", help="Verify every input without GitHub API writes")
    args = parser.parse_args()
    try:
        plan_path = args.plan.resolve(strict=True)
        plan = parse_plan(plan_path)
        token = None if args.verify_only else github_context(plan.repository)
        readme_path = Path("README.md")
        require(readme_path.is_file() and not readme_path.is_symlink(),
                "Run from the checkout containing the initial README.md")
        with readme_path.open("rb") as stream:
            verified_bytes(stream, plan.readme)
        final_tree = git_tree_oid([plan.readme, *(entry.file for entry in plan.entries)])
        with tempfile.TemporaryDirectory(prefix="azumakagami-import-") as temporary:
            staged = stage_files(plan, plan_path.parent, Path(temporary))
            batches = commit_batches(staged)
            print(f"Verified {len(staged)} frozen files in {len(batches)} batches. Expected tree {final_tree}.",
                  flush=True)
            if not args.verify_only:
                run_import(plan, token, batches, final_tree)
    except ImportFailure as exc:
        print(f"Import stopped. {exc}", file=sys.stderr)
        return 1
    except (OSError, ValueError, EOFError, tarfile.TarError, zipfile.BadZipFile):
        print("Import stopped. A local or archive input could not be read.", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
