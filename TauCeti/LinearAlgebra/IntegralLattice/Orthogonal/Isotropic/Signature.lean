/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Quotient

import TauCeti.LinearAlgebra.BilinearForm.Null.Hyperplane
import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter

/-!
# Signature and definiteness of isotropic quotients

For a nonzero isotropic vector `δ`, we compute the drop of
`sigPos` and `sigNeg` by `1` for a nondegenerate lattice,
and negative definiteness of `L.isotropicQuotient δ` when `L` is nondegenerate with `L.sigPos = 1`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

private theorem sig_isotropicQuotient_add_one (L : IntegralLattice V) [L.IsNondegenerate]
    {δ : L} (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).sigPos + 1 = L.sigPos ∧
      (L.isotropicQuotient δ).sigNeg + 1 = L.sigNeg := by
  have := L.finiteDimensional
  let S := L.integralForm.orthogonal (ℤ ∙ δ)
  let W := LinearMap.range (L.restrictMap S)
  let Q := L.form.toQuadraticMap
  have hd := L.form_nondegenerate
  have hn : L.form.IsNull (δ : V) := LinearMap.BilinForm.isNull_iff.mpr
    ⟨by rw [← L.integralForm_cast, h0, Int.cast_zero], Submodule.coe_eq_zero.not.mpr hδ⟩
  have hξ : L.form (δ : V) ≠ 0 := fun h ↦ hn.ne_zero (hd.1 _ fun x ↦ by
    simpa only [LinearMap.zero_apply] using LinearMap.congr_fun h x)
  have hs := LinearMap.BilinForm.sigPos_sigNeg_restrict_ker_of_null hd L.isSymm
    (ξ := L.form.toDual hd δ) hξ (by
      rw [LinearEquiv.symm_apply_apply]
      exact (LinearMap.BilinForm.isNull_iff.mp hn).1)
  have hdual : L.form.toDual hd δ = L.form (δ : V) := by
    ext y; rw [LinearMap.BilinForm.toDual_def]
  rw [hdual] at hs
  rw [← L.range_restrictMap_orthogonal_span_singleton_eq_ker δ] at hs
  obtain ⟨hn', hp'⟩ := hn.sigNeg_pos_and_sigPos_pos L.isSymm hd
  have hQ : (Q.restrict W).comp (L.restrictMap S).rangeRestrict =
      (L.restrict S).form.toQuadraticMap := by
    ext x
    simp only [QuadraticMap.comp_apply, QuadraticMap.restrict_apply, Q,
      LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.rangeRestrict, LinearMap.codRestrict_apply,
      L.form_restrictMap]
  unfold isotropicQuotient
  rw [sigPos_radicalQuotient, sigNeg_radicalQuotient]
  dsimp only [sigPos, sigNeg]
  rw [← hQ, QuadraticForm.sigPos_comp_of_surjective _ (L.restrictMap S).surjective_rangeRestrict,
    QuadraticForm.sigNeg_comp_of_surjective _ (L.restrictMap S).surjective_rangeRestrict]
  exact ⟨hs.1.symm ▸ Nat.sub_add_cancel hp', hs.2.symm ▸ Nat.sub_add_cancel hn'⟩

/-- In a nondegenerate lattice, forming `L.isotropicQuotient δ` for a nonzero isotropic vector `δ`
decreases the positive index of inertia by `1`. -/
theorem sigPos_isotropicQuotient_add_one (L : IntegralLattice V) [L.IsNondegenerate]
    {δ : L} (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).sigPos + 1 = L.sigPos :=
  (L.sig_isotropicQuotient_add_one hδ h0).1

/-- In a nondegenerate lattice, forming `L.isotropicQuotient δ` for a nonzero isotropic vector `δ`
decreases the negative index of inertia by `1`. -/
theorem sigNeg_isotropicQuotient_add_one (L : IntegralLattice V) [L.IsNondegenerate]
    {δ : L} (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).sigNeg + 1 = L.sigNeg :=
  (L.sig_isotropicQuotient_add_one hδ h0).2

/-- In a nondegenerate lattice of positive index `1`, the radical quotient of the orthogonal
complement of any nonzero isotropic vector is negative definite. -/
theorem isNegDef_isotropicQuotient_of_sigPos_eq_one (L : IntegralLattice V) [L.IsNondegenerate]
    (hsig : L.sigPos = 1) {δ : L} (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).IsNegDef := by
  have hpos := L.sigPos_isotropicQuotient_add_one hδ h0
  rw [isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero]
  refine ⟨by omega, ?_⟩
  exact (L.isotropicQuotient δ).radical_eq_bot_iff_sigNull_eq_zero.mp
    (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radical_radicalQuotient_eq_bot

end TauCeti.IntegralLattice
