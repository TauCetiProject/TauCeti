/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Quotient

import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Splitting
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

/-!
# Signature and definiteness of isotropic quotients

For a nonzero isotropic vector `δ`, we compute the signature of the plane spanned by `δ` and
a partner pairing to `1`, the drop of `sigPos` and `sigNeg` by `1` for a nondegenerate lattice,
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

/-- The plane spanned by an isotropic vector `v` and a partner `w` with `v · w = 1` has signature
`(1, 0, 1)`. -/
theorem signature_restrict_span_pair (L : IntegralLattice V) {v w : L}
    (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1) :
    (L.restrict (Submodule.span ℤ (Set.range ![v, w]))).signature = (1, 0, 1) := by
  let S := Submodule.span ℤ (Set.range ![v, w])
  have hdet : (L.restrict S).determinant = -1 := by
    rw [restrict_def, determinant_eq_gramDet _ (L.spanPairBasis hv hvw), gramDet_def,
      L.gramMatrix_spanPairBasis hv hvw, Matrix.det_fin_two_of]
    norm_num
  have hdisc : (L.restrict S).discriminant = 1 := by
    rw [(L.restrict S).discriminant_def, hdet]; decide
  have hnd : (L.restrict S).form.Nondegenerate :=
    ((L.restrict S).isUnimodular_iff_discriminant_eq_one.mpr hdisc).nondegenerate
  have hnull := (L.restrict S).sigNull_eq_zero_of_nondegenerate hnd
  have hsum : (L.restrict S).sigPos + (L.restrict S).sigNull + (L.restrict S).sigNeg = 2 := by
    rw [(L.restrict S).signature_sum_eq_finrank, ← (L.restrict S).finrank_carrier,
      restrict_def, Module.finrank_eq_card_basis (L.spanPairBasis hv hvw)]; simp
  have hsign := (L.restrict S).determinant_eq_neg_one_pow_sigNeg_mul_discriminant
  rw [hdet, hdisc, Nat.cast_one, mul_one] at hsign
  have hneg : (L.restrict S).sigNeg = 1 := by
    have hle : (L.restrict S).sigNeg ≤ 2 := by omega
    interval_cases (L.restrict S).sigNeg <;> norm_num at hsign; rfl
  exact Prod.ext (show (L.restrict S).sigPos = 1 by omega) (Prod.ext hnull hneg)

private theorem sig_isotropicQuotient_add_one (L : IntegralLattice V) [L.IsNondegenerate]
    {δ : L} (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).sigPos + 1 = L.sigPos ∧
      (L.isotropicQuotient δ).sigNeg + 1 = L.sigNeg := by
  have := L.finiteDimensional
  let S := L.integralForm.orthogonal (ℤ ∙ δ)
  let W := LinearMap.range (L.restrictMap S)
  let Q := L.form.toQuadraticMap
  have hW : finrank ℚ W + 1 = finrank ℚ V := by
    rw [L.finrank_range_restrictMap S, ← L.finrank_carrier]
    exact L.finrank_orthogonal_span_singleton_add_one_of_ne_zero hδ
  have hQ : (Q.restrict W).comp (L.restrictMap S).rangeRestrict =
      (L.restrict S).form.toQuadraticMap := by
    ext x
    exact L.form_restrictMap S x x
  have hp := QuadraticForm.sigPos_le_sigPos_restrict_add Q W
  have hn := QuadraticForm.sigNeg_le_sigNeg_restrict_add Q W
  rw [← QuadraticForm.sigPos_comp_of_surjective _ (L.restrictMap S).surjective_rangeRestrict,
    hQ] at hp
  rw [← QuadraticForm.sigNeg_comp_of_surjective _ (L.restrictMap S).surjective_rangeRestrict,
    hQ] at hn
  have hL := L.signature_sum_eq_finrank
  have hE := (L.isotropicQuotient δ).signature_sum_eq_finrank
  have hr := L.finrank_isotropicQuotient_add_two hδ h0
  rw [finrank_carrier, finrank_carrier] at hr
  have hz := L.sigNull_eq_zero_of_nondegenerate L.form_nondegenerate
  have he := (L.isotropicQuotient δ).radical_eq_bot_iff_sigNull_eq_zero.mp
    (L.restrict S).radical_radicalQuotient_eq_bot
  rw [show (L.isotropicQuotient δ).sigPos = (L.restrict S).sigPos from
    (L.restrict S).sigPos_radicalQuotient, show (L.isotropicQuotient δ).sigNeg =
    (L.restrict S).sigNeg from (L.restrict S).sigNeg_radicalQuotient] at hE ⊢
  -- The lattice indices abbreviate the quadratic indices, and Q is the ambient form.
  change L.sigPos ≤ (L.restrict S).sigPos + (finrank ℚ V - finrank ℚ W) at hp
  change L.sigNeg ≤ (L.restrict S).sigNeg + (finrank ℚ V - finrank ℚ W) at hn
  omega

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

/-- In a nondegenerate lattice of positive index `1`, the quotient by any nonzero isotropic
vector is negative definite. -/
theorem isNegDef_isotropicQuotient_of_sigPos_eq_one (L : IntegralLattice V) [L.IsNondegenerate]
    (hsig : L.sigPos = 1) {δ : L} (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).IsNegDef := by
  have hpos := L.sigPos_isotropicQuotient_add_one hδ h0
  rw [isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero]
  refine ⟨by omega, ?_⟩
  exact (L.isotropicQuotient δ).radical_eq_bot_iff_sigNull_eq_zero.mp
    (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radical_radicalQuotient_eq_bot

end TauCeti.IntegralLattice
