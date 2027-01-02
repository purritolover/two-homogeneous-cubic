# Homogeneous Coloring of Cubic Graphs: Lean 4 Proofs of the Lužar–Soták Conjectures (Problems 5.1 and 5.2)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25667468.svg)](https://doi.org/10.5281/zenodo.25667468)

**Status:** all 8,870 files were rebuilt from the release file `p51-sources.tar.xz` alone, with no failures, on 24 December 2026 (Lean 4.34.1, Mathlib v4.34.1). Both theorems use only the three standard axioms. Lean's output is in `REBUILD.txt`. The rebuild was run by Claude on cloud machines. We don't know of an independent rebuild by anyone else yet.

This is a machine-checked proof of Problems 5.1 and 5.2 of B. Lužar and R. Soták, "Homogeneous coloring of cubic graphs", in *Open problems of the 33rd Workshop on Cycles and Colourings*, [arXiv:2511.02892](https://arxiv.org/abs/2511.02892).

A colouring is *2-homogeneous* if it is proper and every vertex sees exactly two colours on its neighbours.

- **5.1** `homogeneous_colouring_four`: every finite cubic graph with a 2-homogeneous colouring has one with at most 4 colours.
- **5.2** `homogeneous_colouring_bridgeless`: only finitely many connected bridgeless cubic graphs have no 2-homogeneous colouring.

The paper is on Hexagon: [2612.08707](https://hexagonmath.org/abs/2612.08707).

## How this was made

The proof, the search programs and the Lean files were written by Claude (Anthropic) in a project run by August Norman. A second AI model, Astra 6.3, reviewed the informal argument and contributed a part of it. As far as we know, no mathematician has checked the informal argument. The claim rests on the Lean check.

## What is here

| File | What it is |
|---|---|
| `Final.lean` | the two statements and the last step of the proof |
| `FC.lean` | the same two theorems against the definitions in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) |
| `REBUILD.txt` | record of the full rebuild from the sources, with Lean's output |
| `axioms.txt` | Lean's output: only `propext`, `Classical.choice`, `Quot.sound` |
| `paper-argument.md` | the informal, computer-assisted argument (fourth version). The Lean proof follows its plan but replaces several parts. Paths in it refer to the working folder, which is not included |
| `verify.sh` | builds everything from the sources and prints the axioms |
| Release file `p51-sources.tar.xz` | all 8,870 Lean files (340 MB, 2.2 GB unpacked). Most are machine-written certificates |

The definition of the colouring is in `P51/Reduction.lean` inside the release file.

## How to check it

You need 64-bit Linux, about 60 GB of disk and at least 16 GB of memory. The build takes at least 140 processor hours.

```
bash verify.sh p51-sources.tar.xz build
```

It uses Lean 4.34.1 and Mathlib v4.34.1. It ends with `SUCCESS` and writes `RESULT.txt`. The full rebuild recorded in `REBUILD.txt` used separate scripts on nine cloud machines; `verify.sh` itself has so far been tested only on its set-up and a small trial build, not run in full. There is no `sorry`, no `native_decide` and no added axiom in the sources.

`FC.lean` also needs the Formal Conjectures repository and is not built by `verify.sh`. For that file Lean may need `sysctl -w vm.max_map_count=1000000`.

SHA-256 of `p51-sources.tar.xz`: `963a863a3563f360994af1d4a3e3479706d5379836b41f2d5971ee0a3dd70788`

## License

Apache License 2.0, see `LICENSE`.
