/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum

import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isometry
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

/-!
# Evenness, signature, and definiteness of isotropic quotients

Given an integral lattice `L` and a nonzero isotropic vector `δ : L`, this file records how
evenness and signature behave under restriction and passage to `L.isotropicQuotient δ`:
evenness from `L` even or `δ` characteristic, signature `(1, 0, 1)` for a plane spanned by `δ` and
a partner pairing to `1`, the drop of `sigPos` and `sigNeg` by `1` for a nondegenerate lattice
with such a partner or for a unimodular lattice,
and negative definiteness of `L.isotropicQuotient δ` when `L` is unimodular with `L.sigPos = 1`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- If `δ` is a characteristic vector of `L`, then every vector orthogonal to `δ` has even norm,
so `L.isotropicQuotient δ` is even. -/
theorem isEven_isotropicQuotient_of_isCharacteristicVector {L : IntegralLattice V} {δ : L}
    (hδ : L.IsCharacteristicVector δ) : (L.isotropicQuotient δ).IsEven := by
  refine L.isEven_isotropicQuotient δ fun x hx ↦ ?_
  have h0 : L.integralForm δ x = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) δ (mem_span_singleton_self δ)
  have hmod : L.integralForm δ x ≡ L.integralNorm x [ZMOD 2] :=
    (L.isCharacteristicVector_iff δ).mp hδ x
  rw [h0] at hmod
  exact even_iff_two_dvd.mpr (by simpa only [Int.modEq_iff_dvd, sub_zero] using hmod)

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
  have hnull : (L.restrict S).sigNull = 0 := by
    by_contra hne
    exact ((L.restrict S).isDegenerate_iff_not_nondegenerate.mp
      ((L.restrict S).isDegenerate_iff_sigNull_pos.mpr (Nat.pos_of_ne_zero hne))) hnd
  have hsum : (L.restrict S).sigPos + (L.restrict S).sigNull + (L.restrict S).sigNeg = 2 := by
    rw [(L.restrict S).signature_sum_eq_finrank, ← (L.restrict S).finrank_carrier,
      restrict_def, Module.finrank_eq_card_basis (L.spanPairBasis hv hvw)]; simp
  have hsign := (L.restrict S).determinant_eq_neg_one_pow_sigNeg_mul_discriminant
  rw [hdet, hdisc, Nat.cast_one, mul_one] at hsign
  have hneg : (L.restrict S).sigNeg = 1 := by
    have hle : (L.restrict S).sigNeg ≤ 2 := by omega
    interval_cases (L.restrict S).sigNeg <;> norm_num at hsign; rfl
  exact Prod.ext (show (L.restrict S).sigPos = 1 by omega) (Prod.ext hnull hneg)

private theorem sig_isotropicQuotient_add_one_of_integralForm_eq_one (L : IntegralLattice V)
    [L.IsNondegenerate] {δ e : L} (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1) :
    (L.isotropicQuotient δ).sigPos + 1 = L.sigPos ∧
      (L.isotropicQuotient δ).sigNeg + 1 = L.sigNeg := by
  let S := Submodule.span ℤ (Set.range ![δ, e])
  have hsplit := L.orthogonalSplittingIsometry S (L.bijective_restrict_span_pair h0 he)
  have hQ := L.orthogonalSpanPairIsometryIsotropicQuotient h0 he
  have hP : (ofIntegralForm (L.integralForm.restrict S)
      (L.isSymm_integralForm.restrict S)).signature = (1, 0, 1) := by
    rw [← L.restrict_def S]; exact L.signature_restrict_span_pair h0 he
  have hsigPos : L.sigPos = (ofIntegralForm (L.integralForm.restrict S)
      (L.isSymm_integralForm.restrict S)).sigPos + (L.isotropicQuotient δ).sigPos := by
    rw [← hsplit.sigPos_eq, sigPos_orthogonalSum, hQ.sigPos_eq]
  have hsigNeg : L.sigNeg = (ofIntegralForm (L.integralForm.restrict S)
      (L.isSymm_integralForm.restrict S)).sigNeg + (L.isotropicQuotient δ).sigNeg := by
    rw [← hsplit.sigNeg_eq, sigNeg_orthogonalSum, hQ.sigNeg_eq]
  simp only [signature, Prod.mk.injEq] at hP; exact ⟨by omega, by omega⟩

/-- In a nondegenerate lattice, an isotropic vector `δ` with a partner `e` satisfying `δ · e = 1`
has `(L.isotropicQuotient δ).sigPos + 1 = L.sigPos`. -/
theorem sigPos_isotropicQuotient_add_one_of_integralForm_eq_one (L : IntegralLattice V)
    [L.IsNondegenerate] {δ e : L} (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1) :
    (L.isotropicQuotient δ).sigPos + 1 = L.sigPos :=
  (L.sig_isotropicQuotient_add_one_of_integralForm_eq_one h0 he).1

/-- In a nondegenerate lattice, an isotropic vector `δ` with a partner `e` satisfying `δ · e = 1`
has `(L.isotropicQuotient δ).sigNeg + 1 = L.sigNeg`. -/
theorem sigNeg_isotropicQuotient_add_one_of_integralForm_eq_one (L : IntegralLattice V)
    [L.IsNondegenerate] {δ e : L} (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1) :
    (L.isotropicQuotient δ).sigNeg + 1 = L.sigNeg :=
  (L.sig_isotropicQuotient_add_one_of_integralForm_eq_one h0 he).2

private theorem sig_isotropicQuotient_add_one (L : IntegralLattice V) (hL : L.IsUnimodular)
    {δ : L} (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).sigPos + 1 = L.sigPos ∧
      (L.isotropicQuotient δ).sigNeg + 1 = L.sigNeg := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  obtain ⟨p, hp, hp0, hperp⟩ := L.exists_isPrimitive_isotropic_orthogonal_eq hδ h0
  obtain ⟨e, he⟩ := hL.exists_integralForm_eq_one hp
  -- The radical quotient depends only on the orthogonal submodule.
  rw [isotropicQuotient, hperp]
  exact L.sig_isotropicQuotient_add_one_of_integralForm_eq_one hp0 he

/-- In a unimodular lattice, passing to `L.isotropicQuotient δ` for a nonzero isotropic vector `δ`
decreases the positive index of inertia by `1`. -/
theorem sigPos_isotropicQuotient_add_one (L : IntegralLattice V) (hL : L.IsUnimodular)
    {δ : L} (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).sigPos + 1 = L.sigPos :=
  (L.sig_isotropicQuotient_add_one hL hδ h0).1

/-- In a unimodular lattice, passing to `L.isotropicQuotient δ` for a nonzero isotropic vector `δ`
decreases the negative index of inertia by `1`. -/
theorem sigNeg_isotropicQuotient_add_one (L : IntegralLattice V) (hL : L.IsUnimodular)
    {δ : L} (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).sigNeg + 1 = L.sigNeg :=
  (L.sig_isotropicQuotient_add_one hL hδ h0).2

/-- In a unimodular lattice of positive index `1`, the isotropic quotient of any nonzero isotropic
vector is negative definite. -/
theorem isNegDef_isotropicQuotient_of_sigPos_eq_one (L : IntegralLattice V) (hL : L.IsUnimodular)
    (hsig : L.sigPos = 1) {δ : L} (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).IsNegDef := by
  have hpos := L.sigPos_isotropicQuotient_add_one hL hδ h0
  rw [isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero]
  refine ⟨by omega, ?_⟩
  exact (L.isotropicQuotient δ).radical_eq_bot_iff_sigNull_eq_zero.mp
    (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radical_radicalQuotient_eq_bot

end TauCeti.IntegralLattice
