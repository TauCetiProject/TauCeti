/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!
# The finite open adjacency-spectrum chain `P_N`: observables and fundamental mode

This file defines the finite open adjacency-spectrum chain `P_N` on `ℓ²(Fin N)` under
`TauCeti.OpenChain`:
- `openChainAdj N` : the real adjacency matrix `A(P_N)` of the `N`-vertex path graph.
- `openHamiltonian t N` : the adjacency-spectrum Hamiltonian `H = -t · A(P_N)`.
- `positionOp a N` : the diagonal position observable `(X ψ)_i = a (i + 1) ψ_i`.
- `modeOneState d` : the fundamental transport mode `pathSinVec d 1`, of unit norm when `1 ≤ d`
  and equal to `0` when `d = 0`.

It proves symmetry (`IsHermitian`) of `openChainAdj`, `openHamiltonian`, and `positionOp`.

These are the Hamiltonian, the position observable and the normalized lowest sine mode of the
path-graph chain, the objects needed to state transport and uncertainty bounds for it.
The matrices are real symmetric, hence Hermitian observables. Reading `⟨ψ, M ψ⟩` as an expectation
value or variance requires a unit vector `ψ`; the definitions here do not normalize their input.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4,
  p. 9.
-/

public section

open Matrix Real

namespace TauCeti.OpenChain

/-- The real adjacency matrix `A(P_N)` of the open `N`-site chain on `ℓ²(Fin N)`. -/
noncomputable def openChainAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (SimpleGraph.pathGraph N).adjMatrix ℝ

/-- `openChainAdj N = (SimpleGraph.pathGraph N).adjMatrix ℝ`. -/
theorem openChainAdj_def (N : ℕ) : openChainAdj N = (SimpleGraph.pathGraph N).adjMatrix ℝ :=
  (rfl)

/-- The open adjacency-spectrum Hamiltonian `H = -t · A(P_N)` with scale `t`. -/
noncomputable def openHamiltonian (t : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (-t) • openChainAdj N

/-- `H = -t · A(P_N)`. -/
theorem openHamiltonian_def (t : ℝ) (N : ℕ) : openHamiltonian t N = (-t) • openChainAdj N :=
  (rfl)

/-- Position observable `X` on `ℓ²(Fin N)` with lattice spacing `a`: `(X ψ)_i = a (i + 1) ψ_i`. -/
noncomputable def positionOp (a : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N => a * ((i : ℝ) + 1)

/-- `positionOp a N = Matrix.diagonal fun i : Fin N => a * ((i : ℝ) + 1)`. -/
theorem positionOp_def (a : ℝ) (N : ℕ) :
    positionOp a N = Matrix.diagonal fun i : Fin N => a * ((i : ℝ) + 1) :=
  (rfl)

/-- Diagonal entries of `positionOp a N`: `positionOp a N i i = a * ((i : ℝ) + 1)`. -/
@[simp]
theorem positionOp_apply_eq (a : ℝ) (N : ℕ) (i : Fin N) :
    positionOp a N i i = a * ((i : ℝ) + 1) := by
  simp [positionOp_def]

/-- Off-diagonal entries of `positionOp a N` vanish. -/
@[simp]
theorem positionOp_apply_ne (a : ℝ) (N : ℕ) {i j : Fin N} (h : i ≠ j) :
    positionOp a N i j = 0 := by
  simp [positionOp_def, Matrix.diagonal_apply_ne _ h]

/-- The entries of the position observable: `a (i + 1)` on the diagonal, `0` off it. -/
theorem positionOp_apply (a : ℝ) (N : ℕ) (i j : Fin N) :
    positionOp a N i j = if i = j then a * ((i : ℝ) + 1) else 0 := by
  simp [positionOp_def, Matrix.diagonal_apply]

/-- Fundamental transport mode `pathSinVec d 1` on the `d`-site open chain, normalized to unit
norm for `1 ≤ d` and equal to `0` for `d = 0`. -/
noncomputable def modeOneState (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  NormedSpace.normalize (WithLp.toLp 2 (pathSinVec d 1))

/-- `modeOneState d = NormedSpace.normalize (WithLp.toLp 2 (pathSinVec d 1))`. -/
theorem modeOneState_def (d : ℕ) :
    modeOneState d = NormedSpace.normalize (WithLp.toLp 2 (pathSinVec d 1)) :=
  (rfl)

/-- The adjacency matrix `openChainAdj N` is symmetric (`IsHermitian`). -/
theorem isHermitian_openChainAdj (N : ℕ) : (openChainAdj N).IsHermitian :=
  (SimpleGraph.pathGraph N).isHermitian_adjMatrix ℝ

/-- The open adjacency-spectrum Hamiltonian `openHamiltonian t N` is symmetric (`IsHermitian`). -/
theorem isHermitian_openHamiltonian (t : ℝ) (N : ℕ) : (openHamiltonian t N).IsHermitian := by
  unfold openHamiltonian
  exact (isHermitian_openChainAdj N).smul (IsSelfAdjoint.all (-t))

/-- The position observable `positionOp a N` is symmetric (`IsHermitian`). -/
theorem isHermitian_positionOp (a : ℝ) (N : ℕ) : (positionOp a N).IsHermitian := by
  unfold positionOp
  exact Matrix.isHermitian_diagonal _

end TauCeti.OpenChain
