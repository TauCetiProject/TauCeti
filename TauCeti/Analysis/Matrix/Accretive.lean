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
is invertible, congruent to a diagonal matrix with entries in the open right half-plane, and closed
under conjugate transpose, principal submatrices, congruence by invertible matrices, inversion, and
openness in the matrix topology.

The definition, invertibility and congruence arguments adapt the formalization in `grh-lean`,
`src/Lib/General/Analysis/GaussianIntegral.lean` (see
`TauCeti.Analysis.SpecialFunctions.Gaussian.Accretive.Basic` for provenance); the openness,
congruence, inversion, and `det_ne_zero_and_inv_mul` closure properties adapt
`Matrix.IsAccretive.setOf_mem_nhds`, `Matrix.IsAccretive.conjTranspose_mul_mul`, and
`Matrix.IsAccretive.det_ne_zero_and_inv_mul` from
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

/-- Any principal submatrix of a strictly accretive matrix along an injective index map is strictly
accretive. -/
theorem IsStrictlyAccretive.submatrix {κ : Type*} (hA : A.IsStrictlyAccretive) {e : κ → ι}
    (he : Function.Injective e) : (A.submatrix e e).IsStrictlyAccretive := by
  simpa [isStrictlyAccretive_iff_posDef, submatrix_add, conjTranspose_submatrix] using
    (isStrictlyAccretive_iff_posDef.mp hA).submatrix he

/-- Congruence by an invertible matrix preserves strict accretivity: if `A` is strictly accretive
and `k.det ≠ 0`, then `kᴴ * A * k` is strictly accretive. -/
theorem IsStrictlyAccretive.conjTranspose_mul_mul [Fintype ι] [DecidableEq ι]
    (hA : A.IsStrictlyAccretive) {k : Matrix ι ι ℂ} (hk : k.det ≠ 0) :
    (kᴴ * A * k).IsStrictlyAccretive := by
  simpa [isStrictlyAccretive_iff_posDef, Matrix.mul_assoc, mul_add, add_mul] using
    (isStrictlyAccretive_iff_posDef.mp hA).conjTranspose_mul_mul_same
      (mulVec_injective_of_det_ne_zero hk)

/-- The inverse of a strictly accretive matrix is strictly accretive. -/
theorem IsStrictlyAccretive.inv [Fintype ι] [DecidableEq ι] (hA : A.IsStrictlyAccretive) :
    A⁻¹.IsStrictlyAccretive := by
  have hdet : A.det ≠ 0 := hA.det_ne_zero
  have h : A⁻¹ᴴ.IsStrictlyAccretive := by
    have hmul : A⁻¹ᴴ * A * A⁻¹ = A⁻¹ᴴ := by
      rw [Matrix.mul_assoc, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
    rw [← hmul]
    exact hA.conjTranspose_mul_mul (by simp [det_nonsing_inv, hdet])
  simpa [conjTranspose_conjTranspose] using h.conjTranspose

/-- If `k⁻¹ * A` is strictly accretive, then `A` has nonzero determinant and `A⁻¹ * k` is strictly
accretive. -/
theorem IsStrictlyAccretive.det_ne_zero_and_inv_mul [Fintype ι] [DecidableEq ι]
    {k : Matrix ι ι ℂ} (h : (k⁻¹ * A).IsStrictlyAccretive) :
    A.det ≠ 0 ∧ (A⁻¹ * k).IsStrictlyAccretive := by
  have hdet : k.det ≠ 0 ∧ A.det ≠ 0 := by simpa [det_mul, det_nonsing_inv] using h.det_ne_zero
  have hinv : (k⁻¹ * A)⁻¹ = A⁻¹ * k := by
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet.1)]
  exact ⟨hdet.2, hinv ▸ h.inv⟩

/-- The set of strictly accretive `ι × ι` complex matrices is open. -/
theorem isOpen_setOf_isStrictlyAccretive [Finite ι] :
    IsOpen {M : Matrix ι ι ℂ | M.IsStrictlyAccretive} := by
  have hcont : Continuous fun M : Matrix ι ι ℂ ↦
      (⟨M + Mᴴ, by
        simp only [selfAdjoint.mem_iff, star_add, star_eq_conjTranspose,
          conjTranspose_conjTranspose, add_comm]⟩ : selfAdjoint (Matrix ι ι ℂ)) :=
    (continuous_id.add continuous_star).subtype_mk _
  exact isOpen_setOfPred_posDef_selfAdjoint.preimage hcont

end Matrix
