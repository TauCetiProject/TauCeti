/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.JacobiSOR
import TauCeti.Analysis.Matrix.DiscreteLyapunov
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.Topology.Algebra.IsOpenUnits
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# The Householder–John theorem

Let `A = M - N` be a splitting of a square matrix over `ℝ` or `ℂ`, with `M` invertible and
`Mᴴ + N` positive definite. The theorem of Householder and John, with its converse, says that the
powers of the iteration matrix `G = M⁻¹ * N` tend to zero, that is `G` has spectral radius less
than one, if and only if `A` is positive definite.

With `Q = M⁻¹ * A`, so that `G = 1 - Q`, the splitting satisfies the identity

  `A - Gᴴ * A * G = Qᴴ * (Mᴴ + N) * Q`

for Hermitian `A`, and `A` is Hermitian since `Mᴴ + N` is. If `A` is positive definite, then `Q`
is invertible, so `A - Gᴴ * A * G` is positive definite, and the powers of `G` tend to zero by
`Matrix.isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`. Conversely, if the powers
of `G` tend to zero, then `Q = 1 - G` is invertible, `A - Gᴴ * A * G` is again positive definite,
and `A` is positive definite by
`Matrix.posDef_of_isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`.

For a positive definite matrix `A` with diagonal part `D`, the Jacobi splitting `M = D`,
`N = D - A` has `Mᴴ + N = 2 • D - A`, and the splitting `2 • D - A = D - (A - D)` has
`Mᴴ + N = A` and iteration matrix `-jacobiMatrix A`. Both directions of the Jacobi criterion
follow: the Jacobi matrix has spectral radius less than one if and only if `2 • D - A` is positive
definite.

## Main results

* `Matrix.sub_conjTranspose_inv_mul_mul_mul_inv_mul`: the identity
  `A - Gᴴ * A * G = Qᴴ * (Mᴴ + N) * Q`.
* `Matrix.isTopologicallyNilpotent_inv_mul_iff_posDef`: the Householder–John theorem with its
  converse, for the powers of `M⁻¹ * N`.
* `Matrix.spectralRadius_inv_mul_lt_one_iff_posDef`: the same for complex matrices, through the
  spectral radius.
* `Matrix.isTopologicallyNilpotent_jacobiMatrix_iff_posDef`,
  `Matrix.spectralRadius_jacobiMatrix_lt_one_iff_posDef`: for positive definite `A`, the Jacobi
  iteration converges if and only if `2 • D - A` is positive definite.

## References

* H. Fawzi, *Numerical Analysis*, Mathematical Tripos Part II, Lecture 16, Michaelmas 2021:
  Theorem 4.12 (the Householder–John theorem) and Corollary 4.13, p. 33, one direction each.
* W. Auzinger and J. M. Melenk, *Iterative Solution of Large Linear Systems*, lecture notes,
  TU Wien, 2023: Theorem 5.2, p. 32, for the Jacobi criterion of real symmetric matrices.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section StarRing

variable {R : Type*} [CommRing R] [StarRing R]

omit [StarRing R] in
/-- For a splitting `A = M - N` with `M` invertible, `M⁻¹ * N = 1 - M⁻¹ * A`. -/
private theorem inv_mul_eq_one_sub_inv_mul {A M N : Matrix ι ι R} (hAMN : A = M - N)
    (hM : IsUnit M) : M⁻¹ * N = 1 - M⁻¹ * A := by
  rw [hAMN, Matrix.mul_sub, nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).1 hM), sub_sub_cancel]

omit [Fintype ι] [DecidableEq ι] in
/-- For a splitting `A = M - N` with `Mᴴ + N` Hermitian, `A` is Hermitian. -/
private theorem isHermitian_of_isHermitian_conjTranspose_add {A M N : Matrix ι ι R}
    (hAMN : A = M - N) (hMN : (Mᴴ + N).IsHermitian) : A.IsHermitian := by
  have h := hMN.eq
  rw [conjTranspose_add, conjTranspose_conjTranspose] at h
  have hN : Nᴴ = Mᴴ + N - M := by rw [← h]; abel
  rw [IsHermitian, hAMN, conjTranspose_sub, hN]
  abel

/-- The energy identity of a splitting `A = M - N` of a Hermitian matrix with `M` invertible:
with `G = M⁻¹ * N` and `Q = M⁻¹ * A`,
`A - Gᴴ * A * G = Qᴴ * (Mᴴ + N) * Q`. -/
theorem sub_conjTranspose_inv_mul_mul_mul_inv_mul {A M N : Matrix ι ι R} (hAMN : A = M - N)
    (hM : IsUnit M) (hA : A.IsHermitian) :
    A - (M⁻¹ * N)ᴴ * A * (M⁻¹ * N) = (M⁻¹ * A)ᴴ * (Mᴴ + N) * (M⁻¹ * A) := by
  have hMd := (isUnit_iff_isUnit_det M).1 hM
  have hN : N = M - A := by rw [hAMN, sub_sub_cancel]
  have hG := inv_mul_eq_one_sub_inv_mul hAMN hM
  set Q := M⁻¹ * A
  have hMQ : M * Q = A := mul_nonsing_inv_cancel_left _ _ hMd
  calc A - (M⁻¹ * N)ᴴ * A * (M⁻¹ * N) = Qᴴ * A + A * Q - Qᴴ * A * Q := by
        rw [hG]
        simp only [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one]
        abel
    _ = Qᴴ * (M * Q) + (M * Q)ᴴ * Q - Qᴴ * A * Q := by rw [hMQ, hA.eq]
    _ = Qᴴ * (Mᴴ + N) * Q := by
        rw [hN, conjTranspose_mul M Q]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc]
        abel

end StarRing

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The Householder–John theorem** with its converse: let `A = M - N` with `M` invertible and
`Mᴴ + N` positive definite. Then the powers of `M⁻¹ * N` tend to zero if and only if `A` is
positive definite. -/
theorem isTopologicallyNilpotent_inv_mul_iff_posDef {A M N : Matrix ι ι 𝕜} (hAMN : A = M - N)
    (hM : IsUnit M) (hMN : (Mᴴ + N).PosDef) :
    IsTopologicallyNilpotent (M⁻¹ * N) ↔ A.PosDef := by
  have hA := isHermitian_of_isHermitian_conjTranspose_add hAMN hMN.isHermitian
  have hQ : M⁻¹ * A = 1 - M⁻¹ * N := by
    rw [inv_mul_eq_one_sub_inv_mul hAMN hM, sub_sub_cancel]
  -- If `M⁻¹ * A` is invertible, then `A - Gᴴ * A * G` is positive definite.
  have hP (hu : IsUnit (M⁻¹ * A)) : (A - (M⁻¹ * N)ᴴ * A * (M⁻¹ * N)).PosDef := by
    rw [sub_conjTranspose_inv_mul_mul_mul_inv_mul hAMN hM hA]
    exact hMN.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
  refine ⟨fun hG ↦ ?_, fun hA' ↦ ?_⟩
  · refine posDef_of_isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul hG (hP ?_)
    rw [hQ]
    exact hG.isUnit_one_sub_of_isOpenUnits
  · exact isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul hA'.posSemidef
      (hP ((isUnit_nonsing_inv_iff.2 hM).mul hA'.isUnit))

/-- **The Jacobi criterion** for a positive definite matrix `A` with diagonal part
`D = diagonal A.diag`: the powers of the Jacobi matrix tend to zero if and only if `2 • D - A` is
positive definite. -/
theorem isTopologicallyNilpotent_jacobiMatrix_iff_posDef {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    IsTopologicallyNilpotent (jacobiMatrix A) ↔ ((2 : 𝕜) • diagonal A.diag - A).PosDef := by
  set D := diagonal A.diag
  have hDd : IsUnit D.det := isUnit_det_diagonal_diag fun i ↦ hA.diag_pos.ne'.isUnit
  have hD : IsUnit D := (isUnit_iff_isUnit_det D).2 hDd
  have hDh : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i ↦ hA.isHermitian.apply i i)
  have hJ : jacobiMatrix A = D⁻¹ * (D - A) := by
    rw [jacobiMatrix_def, Matrix.mul_sub, nonsing_inv_mul _ hDd]
  refine ⟨fun hJ' ↦ ?_, fun h ↦ ?_⟩
  · -- The splitting `2 • D - A = D - (A - D)` has `Dᴴ + (A - D) = A` and iteration matrix
    -- `D⁻¹ * (A - D) = -jacobiMatrix A`.
    refine (isTopologicallyNilpotent_inv_mul_iff_posDef (M := D) (N := A - D)
      (by rw [two_smul]; abel) hD (by rwa [hDh, add_sub_cancel])).1 ?_
    rw [show D⁻¹ * (A - D) = -jacobiMatrix A by rw [hJ, ← Matrix.mul_neg, neg_sub]]
    exact hJ'.neg
  · -- The Jacobi splitting `A = D - (D - A)` has `Dᴴ + (D - A) = 2 • D - A`.
    rw [hJ]
    refine (isTopologicallyNilpotent_inv_mul_iff_posDef (sub_sub_cancel D A).symm hD ?_).2 hA
    rwa [hDh, ← add_sub_assoc, ← two_smul 𝕜]

end RCLike

/-- **The Householder–John theorem** with its converse: let `A = M - N` be a splitting of a complex
matrix with `M` invertible and `Mᴴ + N` positive definite. Then the spectral radius of `M⁻¹ * N`
is less than one if and only if `A` is positive definite. -/
theorem spectralRadius_inv_mul_lt_one_iff_posDef {A M N : Matrix ι ι ℂ} (hAMN : A = M - N)
    (hM : IsUnit M) (hMN : (Mᴴ + N).PosDef) :
    spectralRadius ℂ (M⁻¹ * N) < 1 ↔ A.PosDef := by
  rw [← isTopologicallyNilpotent_iff_spectralRadius_lt_one]
  exact isTopologicallyNilpotent_inv_mul_iff_posDef hAMN hM hMN

/-- For a positive definite complex matrix `A` with diagonal part `D = diagonal A.diag`, the
Jacobi matrix has spectral radius less than one if and only if `2 • D - A` is positive
definite. -/
theorem spectralRadius_jacobiMatrix_lt_one_iff_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    spectralRadius ℂ (jacobiMatrix A) < 1 ↔ ((2 : ℂ) • diagonal A.diag - A).PosDef := by
  rw [← isTopologicallyNilpotent_iff_spectralRadius_lt_one]
  exact isTopologicallyNilpotent_jacobiMatrix_iff_posDef hA

end Matrix
