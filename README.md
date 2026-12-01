# Humble

A probabilistic model checker whose solvers are formally verified in Isabelle/HOL.

## Contents

| path | |
| --- | --- |
| `thys/` | Isabelle theories of the verified solvers (see its README) |
| `wrapper/` | C++ frontend that loads UMB models and runs the solvers (see its README) |
| `generated/` | LLVM IR and C headers exported from `thys/`, which `wrapper/` compiles |
| `CMakeLists.txt` | top-level build |
| `LICENSE` | license |

NOTE: We require Isabelle/HOL version 2026, and Isabelle-LLVM version 2026.

## Prerequisites

- [Isabelle2026](https://isabelle.in.tum.de/), with `isabelle` on `PATH`.
- The [AFP](https://www.isa-afp.org/) release for Isabelle2026, registered as an Isabelle component (isabelle components -u <path to AFP>/thys).
- [Isabelle-LLVM](https://github.com/lammich/isabelle_llvm), branch `2026`, in folder isabelle_llvm (git submodule update --init) or add the path to Isabelle-LLVM in your filesystem to the components (isabelle components -u <path to Isabelle LLVM>/thys)
- CMake 3.15 or later, clang, binutils, and the libarchive, nlohmann-json and Boost
  (`program_options`) development packages. On Debian/Ubuntu:
  `apt install cmake clang binutils libarchive-dev nlohmann-json3-dev libboost-program-options-dev`
- To run `humble`: a CPU with AVX-512F, or [Intel SDE](https://www.intel.com/content/www/us/en/developer/articles/tool/software-development-emulator.html)
  (`sde64 -skx -- ./build/humble ...`).

The Isabelle items are not needed when building without `-DHUMBLE_BUILD_THEORIES=ON`.

## Building (Linux only)

To build the Humble library and tool:

```bash
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DHUMBLE_BUILD_THEORIES=ON
cmake --build build -j
```

Builds the Isabelle session `Humble_LLVM` in `thys/` and copies its exported solvers to `generated/` (Humble library).
Then compiles those solvers with the C++ frontend into a single binary (Humble tool).
Leave out `-DHUMBLE_BUILD_THEORIES=ON` to build from the existing `generated/` without Isabelle.

## Building with Docker

Builds for Linux only! Usage on other operating systems within the container is possible.

Prerequisites: Only Docker. The image installs Isabelle, the AFP and the C++ toolchain inside a container. From the root of the repository:

```bash
git submodule update --init
docker build -t humble .
docker run --rm -it -v "${PWD}/shared:/shared" humble
```

This runs the build above and opens a shell in `/shared` with `humble` on `PATH`. `/shared` is the
`shared/` folder in the repository (created if missing): put models and write results there.

To get `generated/` and `build/humble` in the root of the repository instead:

```bash
docker build --target export --output type=local,dest=. .
```

`build/humble` is linked statically (`-DHUMBLE_STATIC=ON`), so it runs on hosts without its libraries.

## Generated results

| path | |
| --- | --- |
| `thys/fpii/modest_pmin_gs.{ll,h}`, `thys/fpii/modest_pmax_gs.{ll,h}` | solvers as exported by Isabelle |
| `thys/fpii/standalone/`, `thys/mec/standalone/`, `thys/Gabow_SCC/standalone/` | standalone libraries of the individual algorithms |
| `generated/` | copies of all of the above, in the same subfolders as in `thys/` |
| `build/humble` | the model checker |

### Using the libraries

The two solvers compute `Pmin` and `Pmax` of `!avoid U target` on an MDP whose branch
probabilities are intervals. The two `.h` headers declare their C entry points:

```c
void compute_II  (modest_size_t max_iters, modest_size_t n, modest_dec_t epsilon,
                  modest_mdp_t *mdp, modest_ii_res_t *res);    /* modest_pmin_gs.h */
void compute_pmax(modest_size_t max_iters, modest_size_t n, modest_dec_t epsilon,
                  modest_mdp_t *mdp, modest_pmax_res_t *res);  /* modest_pmax_gs.h */
```

`modest_size_t` is `int64_t` and `modest_dec_t` is `double`.

**Building.** Compile the `.ll` files with `clang -c`, and link
[`wrapper/src/lib_isabelle_llvm.c`](wrapper/src/lib_isabelle_llvm.c), which provides
`isabelle_llvm_calloc`, `isabelle_llvm_free` and the abort handlers. The two solvers define the
same internal symbols. To link both into one program, give each its own copy of the support
library and keep only its entry point global, as [wrapper/CMakeLists.txt](wrapper/CMakeLists.txt)
does with `ld -r` and `objcopy --keep-global-symbol`. The code needs an AVX-512F CPU.

**Parameters.**

| parameter | meaning |
| --- | --- |
| `max_iters` | iteration limit |
| `n` | number of states; must be at least 1 |
| `epsilon` | precision: iteration stops once the bounds of state 0 are less than `epsilon` apart |
| `mdp` | the MDP, in compressed sparse row form (below) |
| `res` | filled in by the solver |

The fields of `modest_mdp_t`:

| field | length | content |
| --- | --- | --- |
| `states` | `n + 1` | the choices of state `s` are `states[s]` to `states[s+1] - 1` |
| `transitions` | choices + 1 | the branches of choice `c` are `transitions[c]` to `transitions[c+1] - 1` |
| `branches` | branches | the target state of each branch, below `n` |
| `probabilities` | branches | the probability of each branch, as an interval `{lb, ub}` |
| `avoid`, `target` | `(n + 63) / 64` | bitsets: state `s` is bit `s % 64` of word `s / 64` |

**Preconditions.** The proofs assume a well-formed MDP:

- `states` and `transitions` start at 0 and are strictly increasing, so every state has a choice
  and every choice has a branch.
- `avoid` and `target` are disjoint.
- Each interval encloses the exact probability of its branch, and for each choice those exact
  probabilities are positive and sum to 1. A plain `double` probability is sound only if it is
  exact. A rational one has to be rounded outwards, lower bound down and upper bound up.

**Results.**

- `res->lbs` and `res->ubs` hold a lower and an upper bound on the probability of each state, and
  `res->iterations` the number of iterations taken. The bounds are sound even when `max_iters` is
  reached first; they are then just further apart.
- `compute_II` indexes `lbs` and `ubs` by input state.
- `compute_pmax` solves on the quotient by maximal end components. Its `lbs` and `ubs` have
  `res->build.mecs.mec_count` entries, indexed by quotient state: the bounds of input state `s`
  are at index `res->build.mecs.mec_of[s]`. Because of this, the `epsilon` test applies to
  quotient state 0.
- The solver allocates the result arrays with `calloc`.

[wrapper/src/pmin_solver.cpp](wrapper/src/pmin_solver.cpp) and
[wrapper/src/pmax_solver.cpp](wrapper/src/pmax_solver.cpp) show both calls.

### Using the individual algorithms

The standalone exports in `generated/` provide the building blocks of the solvers separately, each with its own header.
`compute_II_min` and `compute_II_max` (`fpii/standalone/`) run interval iteration with the same parameters as above, but without the MEC quotient, and return the bounds per input state.
`compute_MEC(n, mdp, res)` (`mec/standalone/`) and `compute_SCC(n, mdp, res)` (`Gabow_SCC/standalone/`) compute the maximal end components and the strongly connected components (Gabow's algorithm) of an MDP given without `probabilities`.
They return the number of components and, for each state, the index of its component.

## Interactive proof mode

To check the proofs interactively in jedit (vscode is possible as well):

```bash
isabelle jedit -d . -R Maxred_LLVM
```

