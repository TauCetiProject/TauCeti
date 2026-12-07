/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.JacobiSOR
import TauCeti.Analysis.Matrix.HouseholderJohn
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# The Jacobi iteration for a positive definite matrix

Let `A` be a positive definite matrix over `ℝ` or `ℂ`, with diagonal part `D = diagonal A.diag`.
The powers of the Jacobi matrix `jacobiMatrix A = 1 - D⁻¹ * A` tend to zero (for complex `A`:
its spectral radius over `ℂ` is less than one) if and only if `2 • D - A` is positive definite.

Both directions follow from the Householder–John theorem
(`Matrix.isTopologicallyNilpotent_inv_mul_iff_posDef`). The Jacobi splitting `A = D - (D - A)` has
`Dᴴ + (D - A) = 2 • D - A`. The splitting `2 • D - A = D - (A - D)` has `Dᴴ + (A - D) = A` and
iteration matrix `-jacobiMatrix A`, whose powers tend to zero together with those of
`jacobiMatrix A`.

## Main results

* `Matrix.PosDef.isTopologicallyNilpotent_jacobiMatrix_iff_posDef`: for positive definite `A`,
  the powers of the Jacobi matrix tend to zero if and only if `2 • D - A` is positive definite.
* `Matrix.PosDef.spectralRadius_jacobiMatrix_lt_one_iff_posDef`: the same for complex matrices,
  through the spectral radius.

## References

* H. Fawzi, *Numerical Analysis*, Mathematical Tripos Part II, Lecture 16, Michaelmas 2021:
  Corollary 4.13, p. 33, one direction.
* W. Auzinger and J. M. Melenk, *Iterative Solution of Large Linear Systems*, lecture notes,
  TU Wien, 2023: Theorem 5.2, p. 32, for real symmetric matrices.
-/

public section

open scoped ComplexOrder

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Jacobi criterion** for a positive definite matrix `A` with diagonal part
`D = diagonal A.diag`: the powers of the Jacobi matrix tend to zero if and only if `2 • D - A` is
positive definite. -/
theorem isTopologicallyNilpotent_jacobiMatrix_iff_posDef {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    IsTopologicallyNilpotent (jacobiMatrix A) ↔ ((2 : 𝕜) • diagonal A.diag - A).PosDef := by
  have hDJ := diagonal_diag_mul_jacobiMatrix fun i ↦ hA.diag_pos.ne'.isUnit
  set D := diagonal A.diag
  have hDd : IsUnit D.det := isUnit_det_diagonal_diag fun i ↦ hA.diag_pos.ne'.isUnit
  have hD : IsUnit D := (isUnit_iff_isUnit_det D).2 hDd
  have hDh : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i ↦ hA.isHermitian.apply i i)
  have hJ : jacobiMatrix A = D⁻¹ * (D - A) := by
    rw [← hDJ, nonsing_inv_mul_cancel_left _ _ hDd]
  refine ⟨fun hJ' ↦ ?_, fun h ↦ ?_⟩
  · -- The splitting `2 • D - A = D - (A - D)` has `Dᴴ + (A - D) = A` and iteration matrix
    -- `D⁻¹ * (A - D) = -jacobiMatrix A`.
    refine (isTopologicallyNilpotent_inv_mul_iff_posDef (M := D) (N := A - D)
      (by rw [two_smul]; abel) hD (by rwa [hDh, add_sub_cancel])).1 ?_
    rw [← neg_sub D A, Matrix.mul_neg, ← hJ]
    exact hJ'.neg
  · -- The Jacobi splitting `A = D - (D - A)` has `Dᴴ + (D - A) = 2 • D - A`.
    rw [hJ]
    refine (isTopologicallyNilpotent_inv_mul_iff_posDef (sub_sub_cancel D A).symm hD ?_).2 hA
    rwa [hDh, ← add_sub_assoc, ← two_smul 𝕜]

/-- For a positive definite complex matrix `A` with diagonal part `D = diagonal A.diag`, the
Jacobi matrix has spectral radius less than one if and only if `2 • D - A` is positive
definite. -/
theorem spectralRadius_jacobiMatrix_lt_one_iff_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    spectralRadius ℂ (jacobiMatrix A) < 1 ↔ ((2 : ℂ) • diagonal A.diag - A).PosDef := by
  rw [← isTopologicallyNilpotent_iff_spectralRadius_lt_one]
  exact hA.isTopologicallyNilpotent_jacobiMatrix_iff_posDef

end Matrix.PosDef
