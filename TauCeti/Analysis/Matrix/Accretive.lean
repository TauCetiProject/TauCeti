/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Module
import TauCeti.Analysis.Matrix.PosDef

/-!
# Strictly accretive complex matrices

A complex square matrix is strictly accretive if `A + Aᴴ` is positive definite. Such a matrix
is invertible and congruent to a diagonal matrix with entries in the open right half-plane.
Conjugate transpose, principal submatrices, congruence by matrices with injective `mulVec`, and
inversion all preserve strict accretivity; for a finite index type, the strictly accretive matrices
form an open set in the matrix topology.

The definition, invertibility and congruence arguments adapt the formalization in `grh-lean`,
`src/Lib/General/Analysis/GaussianIntegral.lean` (see
`TauCeti.Analysis.SpecialFunctions.Gaussian.Accretive.Basic` for provenance); the openness,
congruence, and inversion lemmas adapt `Matrix.IsAccretive.setOf_mem_nhds`,
`Matrix.IsAccretive.conjTranspose_mul_mul`, and `Matrix.IsAccretive.det_ne_zero_and_inv_mul` from
`grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Complex CStarAlgebra
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι : Type*} {A : Matrix ι ι ℂ}

/-- A complex square matrix `A` is strictly accretive if `A + Aᴴ` is positive definite. -/
def IsStrictlyAccretive (A : Matrix ι ι ℂ) : Prop := (A + Aᴴ).PosDef

/-- Strict accretivity is equivalent to positive definiteness of `A + Aᴴ`. -/
theorem isStrictlyAccretive_iff_posDef : A.IsStrictlyAccretive ↔ (A + Aᴴ).PosDef := Iff.rfl

/-- Every positive definite complex matrix is strictly accretive. -/
theorem PosDef.isStrictlyAccretive (hA : A.PosDef) : A.IsStrictlyAccretive :=
  isStrictlyAccretive_iff_posDef.mpr (hA.add hA.conjTranspose)

/-- Every strictly accretive matrix has nonzero determinant. -/
theorem IsStrictlyAccretive.det_ne_zero [Fintype ι] [DecidableEq ι] (hA : A.IsStrictlyAccretive) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hdet
  have hpos : 0 < star v ⬝ᵥ (A + Aᴴ) *ᵥ v :=
    (isStrictlyAccretive_iff_posDef.mp hA).dotProduct_mulVec_pos hv_ne
  have hzero : star v ⬝ᵥ (A + Aᴴ) *ᵥ v = 0 := by
    rw [add_mulVec, dotProduct_add, hv, dotProduct_zero, zero_add, mulVec_conjTranspose,
      dotProduct_star, ← dotProduct_mulVec, star_star, hv, dotProduct_zero, star_zero]
  exact hpos.ne' hzero

/-- A strictly accretive matrix `A` is congruent to a diagonal matrix whose entries have strictly
positive real part. -/
theorem IsStrictlyAccretive.exists_eq_conjTranspose_mul_diagonal_mul [Fintype ι] [DecidableEq ι]
    (hA : A.IsStrictlyAccretive) :
    ∃ (p : GL ι ℂ) (d : ι → ℂ),
      A = (p : Matrix ι ι ℂ)ᴴ * diagonal d * (p : Matrix ι ι ℂ) ∧ ∀ i : ι, 0 < (d i).re := by
  obtain ⟨b, hb_unit, hb : A + Aᴴ = star b * b⟩ :=
    isStrictlyPositive_iff_eq_star_mul_self.mp
      (isStrictlyAccretive_iff_posDef.mp hA).isStrictlyPositive
  lift b to GL ι ℂ using hb_unit with B
  set H : Matrix ι ι ℂ := star (B : Matrix ι ι ℂ)⁻¹ * imaginaryPart A * (B : Matrix ι ι ℂ)⁻¹
  have hH : H.IsHermitian := ((imaginaryPart A).prop.conjugate' B⁻¹).isHermitian
  set U : Matrix ι ι ℂ := ↑hH.eigenvectorUnitary
  have h_spectral : U * diagonal (ofReal ∘ hH.eigenvalues) * star U = H := by
    simpa using hH.spectral_theorem.symm
  let d : ι → ℂ := fun i ↦ I * hH.eigenvalues i + 2⁻¹
  have hd : diagonal d = I • diagonal (ofReal ∘ hH.eigenvalues) + (2⁻¹ : ℂ) • 1 := by
    simp [smul_one_eq_diagonal, ← diagonal_smul, d]
  refine ⟨Unitary.toUnits hH.eigenvectorUnitary⁻¹ * B, d, ?_, by simp [d]⟩
  calc
    A = I • (imaginaryPart A : Matrix ι ι ℂ) + (2⁻¹ : ℂ) • (A + Aᴴ) := by
      rw [imaginaryPart_apply_coe, smul_smul, mul_neg, I_mul_I, neg_neg, star_eq_conjTranspose]
      module
    _ = star (B : Matrix ι ι ℂ) * (I • H + (2⁻¹ : ℂ) • 1) * B := by
      simp [mul_add, add_mul, hb, H, ← mul_assoc, ← star_mul]
    _ = star (B : Matrix ι ι ℂ) * (U * diagonal d * star U) * B := by
      simp [hd, mul_add, add_mul, h_spectral, U]
    _ = _ := by simp [U, star_eq_conjTranspose, mul_assoc]

/-- The conjugate transpose of a strictly accretive matrix is strictly accretive. -/
theorem IsStrictlyAccretive.conjTranspose (hA : A.IsStrictlyAccretive) :
    Aᴴ.IsStrictlyAccretive := by
  simpa [isStrictlyAccretive_iff_posDef, add_comm] using hA

/-- A matrix is strictly accretive if and only if its conjugate transpose is strictly accretive. -/
@[simp]
theorem isStrictlyAccretive_conjTranspose_iff :
    Aᴴ.IsStrictlyAccretive ↔ A.IsStrictlyAccretive :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
    IsStrictlyAccretive.conjTranspose⟩

/-- Any principal submatrix of a strictly accretive matrix along an injective index map is strictly
accretive. -/
theorem IsStrictlyAccretive.submatrix {κ : Type*} (hA : A.IsStrictlyAccretive) {e : κ → ι}
    (he : Function.Injective e) : (A.submatrix e e).IsStrictlyAccretive := by
  simpa [isStrictlyAccretive_iff_posDef, submatrix_add, conjTranspose_submatrix] using
    (isStrictlyAccretive_iff_posDef.mp hA).submatrix he

/-- Congruence by a matrix with injective `mulVec` preserves strict accretivity: if `A` is strictly
accretive and `k.mulVec` is injective, then `kᴴ * A * k` is strictly accretive. -/
theorem IsStrictlyAccretive.conjTranspose_mul_mul [Fintype ι] {κ : Type*} [Fintype κ]
    (hA : A.IsStrictlyAccretive) {k : Matrix ι κ ℂ} (hk : Function.Injective k.mulVec) :
    (kᴴ * A * k).IsStrictlyAccretive := by
  simpa [isStrictlyAccretive_iff_posDef, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul] using
    (isStrictlyAccretive_iff_posDef.mp hA).conjTranspose_mul_mul_same hk

/-- The inverse of a strictly accretive matrix is strictly accretive. -/
theorem IsStrictlyAccretive.inv [Fintype ι] [DecidableEq ι] (hA : A.IsStrictlyAccretive) :
    A⁻¹.IsStrictlyAccretive := by
  have hdet : A.det ≠ 0 := hA.det_ne_zero
  have hinv_det : A⁻¹.det ≠ 0 :=
    isUnit_iff_ne_zero.mp (A.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hdet))
  have h : A⁻¹ᴴ.IsStrictlyAccretive := by
    have hmul : A⁻¹ᴴ * A * A⁻¹ = A⁻¹ᴴ :=
      Matrix.mul_nonsing_inv_cancel_right A A⁻¹ᴴ (isUnit_iff_ne_zero.mpr hdet)
    rw [← hmul]
    exact hA.conjTranspose_mul_mul (mulVec_injective_of_det_ne_zero hinv_det)
  exact isStrictlyAccretive_conjTranspose_iff.mp h

/-- A matrix is strictly accretive if and only if its inverse is strictly accretive. -/
@[simp]
theorem isStrictlyAccretive_inv_iff [Fintype ι] [DecidableEq ι] :
    A⁻¹.IsStrictlyAccretive ↔ A.IsStrictlyAccretive := by
  refine ⟨fun h ↦ ?_, IsStrictlyAccretive.inv⟩
  have hdet : A.det ≠ 0 := by
    intro h0
    have := h.det_ne_zero
    simp [det_nonsing_inv, h0] at this
  simpa only [nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)] using h.inv

end Matrix

namespace TauCeti

open scoped Matrix

/-- For a finite index type `ι`, the set of strictly accretive `ι × ι` complex matrices is open. -/
theorem isOpen_setOf_isStrictlyAccretive {ι : Type*} [Finite ι] :
    IsOpen {M : Matrix ι ι ℂ | M.IsStrictlyAccretive} := by
  let f : Matrix ι ι ℂ → selfAdjoint (Matrix ι ι ℂ) :=
    fun M ↦ ⟨M + Mᴴ, by
      rw [← Matrix.star_eq_conjTranspose]
      exact IsSelfAdjoint.add_star_self M⟩
  have hcont : Continuous f := by
    refine Continuous.subtype_mk (continuous_id.add ?_) _
    have hstar : (Matrix.conjTranspose : Matrix ι ι ℂ → Matrix ι ι ℂ) = star :=
      funext fun M ↦ (Matrix.star_eq_conjTranspose M).symm
    rw [hstar]
    exact continuous_star
  have hset : {M : Matrix ι ι ℂ | M.IsStrictlyAccretive} =
      f ⁻¹' {A : selfAdjoint (Matrix ι ι ℂ) | (A : Matrix ι ι ℂ).PosDef} := by
    ext M
    exact Matrix.isStrictlyAccretive_iff_posDef
  rw [hset]
  exact Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hcont

end TauCeti
