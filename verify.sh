#!/bin/bash
# verify.sh SOURCES.tar.xz FOLDER [JOBS] : checks the Lean proof of Problems 5.1 and 5.2 (arXiv:2511.02892) from its sources alone.
# Needs 64-bit Linux (or WSL2 on Windows) with curl, git, tar, xz, zstd and python3, and about 60 GB of free disk.
# JOBS = files checked at the same time. Default: one per 6 GB of memory. The largest file needs about 11 GB.
# It can be stopped and started again with the same command; finished files are kept.
# Set TRIAL=P51.Closure to build only that file and what it needs (a few minutes), to see that the set-up works.
set -euo pipefail
for t in curl git tar xz zstd python3 sha256sum; do command -v $t >/dev/null || { echo "Please install $t first (Ubuntu: sudo apt install curl git xz-utils zstd python3)"; exit 1; }; done
SRC=$(realpath "$1"); mkdir -p "$2"; cd "$2"; D=$(pwd); V=4.34.1
MEM=$(awk '/MemTotal/{print int($2/1048576/6)}' /proc/meminfo); CPU=$(nproc)
JOBS=${3:-$(( MEM<1 ? 1 : (MEM<CPU ? MEM : CPU) ))}
if [ ! -f .unpacked ]; then tar -xJf "$SRC"; (cd P51; sha256sum --quiet -c ../src.sha); touch .unpacked; fi
if grep -lwE 'sorry|native_decide' P51/*.lean; then echo "STOP: unexpected shortcut in the files above"; exit 1; fi
if [ ! -x "lean-$V-linux/bin/lean" ]; then
  curl -fL --retry 3 -o lean.tar.zst "https://github.com/leanprover/lean4/releases/download/v$V/lean-$V-linux.tar.zst"
  tar --zstd -xf lean.tar.zst; rm lean.tar.zst
fi
export PATH="$D/lean-$V-linux/bin:$PATH"
echo "leanprover/lean4:v$V" > lean-toolchain
cat > lakefile.toml <<T
name = "p51"
defaultTargets = ["P51"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.34.1"

[[lean_lib]]
name = "P51"
globs = ["P51.+"]
moreLeanArgs = ["-s", "1000000"]
T
[ -f lake-manifest.json ] || lake update
lake exe cache get
echo "Building with $JOBS files at a time. This is the long part."
LEAN_NUM_THREADS=$JOBS lake build "+${TRIAL:-P51.Final}"
[ -n "${TRIAL:-}" ] && { echo "Trial build finished. This is not the full check."; exit 0; }
cat > Check.lean <<'T'
import P51.Final
#check @P51.homogeneous_colouring_four
#check @P51.homogeneous_colouring_bridgeless
#print axioms P51.homogeneous_colouring_four
#print axioms P51.homogeneous_colouring_bridgeless
T
lake env lean Check.lean | tee RESULT.txt
if [ "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' RESULT.txt)" = 2 ]; then
  echo "SUCCESS: both theorems were built from the sources and use only Lean's three standard axioms." | tee -a RESULT.txt
else echo "NOT CONFIRMED: look at RESULT.txt"; exit 1; fi
