/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.DiscreteLyapunov
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The Householder–John theorem

Let `A = M - N` be a splitting of a square matrix over `ℝ` or `ℂ`, with `M` invertible and
`Mᴴ + N` positive definite. The theorem of Householder and John, with its converse, says that the
powers of the iteration matrix `G = M⁻¹ * N` tend to zero if and only if `A` is positive
definite. For a complex matrix `G`, the powers tend to zero if and only if
`spectralRadius ℂ G < 1`; for a real matrix, the spectral radius is that of its complexification,
not `spectralRadius ℝ G`.

For a Hermitian matrix `A`, a matrix `M` and a matrix `B` with `M * B = A`, and a self-adjoint
scalar `ω`, the relaxed iteration matrix `1 - ω • B` satisfies

  `A - (1 - ω • B)ᴴ * A * (1 - ω • B) = Bᴴ * (ω • (M + Mᴴ) - (ω * ω) • A) * B`.

This identity also gives the energy identity of the successive over-relaxation iteration. With
`ω = 1` and `Q = M⁻¹ * A`, so that `G = 1 - Q`, the splitting satisfies the identity

  `A - Gᴴ * A * G = Qᴴ * (Mᴴ + N) * Q`

for Hermitian `A`, and `A` is Hermitian since `Mᴴ + N` is. If `A` is positive definite, then `Q`
is invertible, so `A - Gᴴ * A * G` is positive definite, and the powers of `G` tend to zero by
`Matrix.isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`. Conversely, if the powers
of `G` tend to zero, then `Q = 1 - G` is invertible, `A - Gᴴ * A * G` is again positive definite,
and `A` is positive definite by
`IsTopologicallyNilpotent.posDef_of_posDef_sub_conjTranspose_mul_mul`.

The Jacobi criterion for positive definite matrices, a consequence of this theorem, is in
`TauCeti.Analysis.Matrix.JacobiSOR.PosDef`.

## Main results

* `Matrix.sub_conjTranspose_one_sub_smul_mul_mul_one_sub_smul`: the identity
  `A - (1 - ω • B)ᴴ * A * (1 - ω • B) = Bᴴ * (ω • (M + Mᴴ) - (ω * ω) • A) * B`.
* `Matrix.sub_conjTranspose_inv_mul_mul_mul_inv_mul`: the identity
  `A - Gᴴ * A * G = Qᴴ * (Mᴴ + N) * Q`.
* `Matrix.isTopologicallyNilpotent_inv_mul_iff_posDef`: the Householder–John theorem with its
  converse, for the powers of `M⁻¹ * N`.
* `Matrix.spectralRadius_inv_mul_lt_one_iff_posDef`: the same for complex matrices, through the
  spectral radius.

## References

* H. Fawzi, *Numerical Analysis*, Mathematical Tripos Part II, Lecture 16, Michaelmas 2021:
  Theorem 4.12 (the Householder–John theorem), p. 33, one direction.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section StarRing

variable {R : Type*} [CommRing R] [StarRing R]

/-- The energy identity of a relaxed splitting: if `A` is Hermitian, `M * B = A` and `ω` is
self-adjoint, then
`A - (1 - ω • B)ᴴ * A * (1 - ω • B) = Bᴴ * (ω • (M + Mᴴ) - (ω * ω) • A) * B`. -/
theorem sub_conjTranspose_one_sub_smul_mul_mul_one_sub_smul {A M B : Matrix ι ι R}
    (hA : A.IsHermitian) (hMB : M * B = A) {ω : R} (hω : IsSelfAdjoint ω) :
    A - (1 - ω • B)ᴴ * A * (1 - ω • B) = Bᴴ * (ω • (M + Mᴴ) - (ω * ω) • A) * B := by
  -- `Bᴴ * A = Bᴴ * M * B` and `A * B = Bᴴ * Mᴴ * B`, from `M * B = A` and `Aᴴ = A`.
  have hBA : ω • (Bᴴ * A) = ω • (Bᴴ * M * B) := by rw [Matrix.mul_assoc, hMB]
  have hAB : ω • (A * B) = ω • (Bᴴ * Mᴴ * B) := by
    conv_lhs => rw [← hA.eq, ← hMB, conjTranspose_mul]
  calc A - (1 - ω • B)ᴴ * A * (1 - ω • B)
      = ω • (A * B) + ω • (Bᴴ * A) - (ω * ω) • (Bᴴ * A * B) := by
        simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hω.star_eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.mul_assoc]
        module
    _ = Bᴴ * (ω • (M + Mᴴ) - (ω * ω) • A) * B := by
        rw [hAB, hBA]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        module

/-- The energy identity of a splitting `A = M - N` of a Hermitian matrix with `M` invertible:
with `G = M⁻¹ * N` and `Q = M⁻¹ * A`,
`A - Gᴴ * A * G = Qᴴ * (Mᴴ + N) * Q`. -/
theorem sub_conjTranspose_inv_mul_mul_mul_inv_mul {A M N : Matrix ι ι R} (hAMN : A = M - N)
    (hM : IsUnit M) (hA : A.IsHermitian) :
    A - (M⁻¹ * N)ᴴ * A * (M⁻¹ * N) = (M⁻¹ * A)ᴴ * (Mᴴ + N) * (M⁻¹ * A) := by
  have hMQ : M * (M⁻¹ * A) = A :=
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det M).1 hM)
  have hG : M⁻¹ * N = 1 - M⁻¹ * A := by rw [inv_mul_eq_one_sub_inv_mul hAMN hM, sub_sub_cancel]
  have hMN : Mᴴ + N = M + Mᴴ - A := by
    rw [hAMN]
    abel
  rw [hG, hMN]
  simpa only [one_smul, one_mul] using
    sub_conjTranspose_one_sub_smul_mul_mul_one_sub_smul hA hMQ (IsSelfAdjoint.one R)

end StarRing

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The Householder–John theorem** with its converse: let `A = M - N` with `M` invertible and
`Mᴴ + N` positive definite. Then the powers of `M⁻¹ * N` tend to zero if and only if `A` is
positive definite. -/
theorem isTopologicallyNilpotent_inv_mul_iff_posDef {A M N : Matrix ι ι 𝕜} (hAMN : A = M - N)
    (hM : IsUnit M) (hMN : (Mᴴ + N).PosDef) :
    IsTopologicallyNilpotent (M⁻¹ * N) ↔ A.PosDef := by
  -- `A = (Mᴴ + M) - (Mᴴ + N)` is a difference of Hermitian matrices.
  have hA : A.IsHermitian := by
    have h := (isHermitian_transpose_add_self M).sub hMN.isHermitian
    rwa [add_sub_add_left_eq_sub, ← hAMN] at h
  have hQ := inv_mul_eq_one_sub_inv_mul hAMN hM
  -- If `M⁻¹ * A` is invertible, then `A - Gᴴ * A * G` is positive definite.
  have hP (hu : IsUnit (M⁻¹ * A)) : (A - (M⁻¹ * N)ᴴ * A * (M⁻¹ * N)).PosDef := by
    rw [sub_conjTranspose_inv_mul_mul_mul_inv_mul hAMN hM hA]
    exact hMN.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
  refine ⟨fun hG ↦ ?_, fun hA' ↦ ?_⟩
  · refine hG.posDef_of_posDef_sub_conjTranspose_mul_mul (hP ?_)
    rw [hQ]
    exact hG.isUnit_one_sub_of_isOpenUnits
  · exact isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul hA'.posSemidef
      (hP ((isUnit_nonsing_inv_iff.2 hM).mul hA'.isUnit))

end RCLike

/-- **The Householder–John theorem** with its converse: let `A = M - N` be a splitting of a complex
matrix with `M` invertible and `Mᴴ + N` positive definite. Then the spectral radius of `M⁻¹ * N`
is less than one if and only if `A` is positive definite. -/
theorem spectralRadius_inv_mul_lt_one_iff_posDef {A M N : Matrix ι ι ℂ} (hAMN : A = M - N)
    (hM : IsUnit M) (hMN : (Mᴴ + N).PosDef) :
    spectralRadius ℂ (M⁻¹ * N) < 1 ↔ A.PosDef := by
  rw [← isTopologicallyNilpotent_iff_spectralRadius_lt_one]
  exact isTopologicallyNilpotent_inv_mul_iff_posDef hAMN hM hMN

end Matrix
