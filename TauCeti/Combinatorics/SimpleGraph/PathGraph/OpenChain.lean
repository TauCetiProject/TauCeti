/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!
# The finite open tight-binding chain: observables and fundamental mode

This file defines the finite open tight-binding chain on `ℓ²(Fin N)` under `TauCeti.OpenChain`
and matrix observable helpers under `Matrix`:
- `Matrix.expectation` and `Matrix.variance` : quadratic-form expectation `A.expectation ψ` and
  variance `A.variance ψ` on `EuclideanSpace ℝ (Fin N)`. Both evaluate the algebraic formulas
  without normalizing `ψ`; their quantum-mechanical interpretation requires a unit vector `ψ` and
  a Hermitian observable `A`.
- `openChainAdj N` : the real adjacency matrix `A(P_N)` of the `N`-vertex path graph.
- `openHamiltonian t N` : the tight-binding Hamiltonian `H = -t · A(P_N)`.
- `positionOp a N` : the diagonal position observable `(X ψ)_i = a (i + 1) ψ_i`.
- `modeOneState d` : the fundamental transport mode `pathSinVec d 1`, normalized to unit norm
  when `1 ≤ d` and equal to `0` when `d = 0`.

It proves symmetry (`IsHermitian`) of `openChainAdj`, `openHamiltonian`, and `positionOp`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4,
  p. 9.
-/

public section

open Matrix Real
open scoped InnerProductSpace

namespace Matrix

/-- Expectation value `⟪ψ, A.toEuclideanLin ψ⟫_ℝ` of an observable `A` in `ψ`.
Evaluates the formula directly without normalizing `ψ`; its quantum-mechanical interpretation
requires `ψ` to be a unit vector and `A` to be Hermitian. -/
noncomputable def expectation {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (ψ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪ψ, A.toEuclideanLin ψ⟫_ℝ

/-- Variance `(A ^ 2).expectation ψ - (A.expectation ψ) ^ 2` of an observable `A` in `ψ`.
Evaluates the displayed formula directly without normalizing `ψ`; its quantum-mechanical
interpretation requires `ψ` to be a unit vector and `A` to be Hermitian. -/
noncomputable def variance {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (ψ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (A ^ 2).expectation ψ - (A.expectation ψ) ^ 2

/-- `A.expectation ψ = ⟪ψ, A.toEuclideanLin ψ⟫_ℝ`. -/
theorem expectation_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ψ : EuclideanSpace ℝ (Fin N)) :
    A.expectation ψ = ⟪ψ, A.toEuclideanLin ψ⟫_ℝ :=
  (rfl)

/-- `A.variance ψ = (A ^ 2).expectation ψ - (A.expectation ψ) ^ 2`. -/
theorem variance_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ψ : EuclideanSpace ℝ (Fin N)) :
    A.variance ψ = (A ^ 2).expectation ψ - (A.expectation ψ) ^ 2 :=
  (rfl)

end Matrix

namespace TauCeti.OpenChain

/-- The real adjacency matrix `A(P_N)` of the open `N`-site chain on `ℓ²(Fin N)`. -/
noncomputable def openChainAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (SimpleGraph.pathGraph N).adjMatrix ℝ

/-- `openChainAdj N = (SimpleGraph.pathGraph N).adjMatrix ℝ`. -/
theorem openChainAdj_def (N : ℕ) : openChainAdj N = (SimpleGraph.pathGraph N).adjMatrix ℝ :=
  (rfl)

/-- The open tight-binding Hamiltonian `H = -t · A(P_N)` with hopping amplitude `t`. -/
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
theorem positionOp_apply_same (a : ℝ) (N : ℕ) (i : Fin N) :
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

/-- The open tight-binding Hamiltonian `openHamiltonian t N` is symmetric (`IsHermitian`). -/
theorem isHermitian_openHamiltonian (t : ℝ) (N : ℕ) : (openHamiltonian t N).IsHermitian := by
  unfold openHamiltonian
  exact (isHermitian_openChainAdj N).smul (IsSelfAdjoint.all (-t))

/-- The position observable `positionOp a N` is symmetric (`IsHermitian`). -/
theorem isHermitian_positionOp (a : ℝ) (N : ℕ) : (positionOp a N).IsHermitian := by
  unfold positionOp
  exact Matrix.isHermitian_diagonal _

end TauCeti.OpenChain
