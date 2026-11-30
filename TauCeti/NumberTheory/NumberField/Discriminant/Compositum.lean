/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# Root discriminants of composita

Taking degree-normalized roots of Mathlib's absolute-discriminant formula
`NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow` gives a product
formula for root discriminants. Coprime discriminants give the linear disjointness
required by that formula when one of the two fields is Galois.
-/

public section

open Module

namespace TauCeti.NumberField

open _root_.NumberField (discr rootDiscr rootDiscr_def)

/-- A compositum of two number fields of coprime discriminants, one Galois, has root
discriminant equal to the product of their root discriminants. -/
theorem rootDiscr_eq_mul_of_isCoprime_discr {L : Type*} [Field L] [NumberField L]
    {K F : IntermediateField ℚ L} [IsGalois ℚ K] (htop : K ⊔ F = ⊤)
    (hcop : IsCoprime (discr K) (discr F)) : rootDiscr L = rootDiscr K * rootDiscr F := by
  have hld := _root_.NumberField.linearDisjoint_of_isGalois_isCoprime_discr (L := L) K F hcop
  have hdeg := hld.finrank_sup
  rw [htop, IntermediateField.finrank_top'] at hdeg
  have hd := _root_.NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow
    L K F hld htop (_root_.NumberField.isCoprime_differentIdeal_of_isCoprime_discr L hcop)
  have hK : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hF : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  simp only [rootDiscr_def, Int.abs_eq_natAbs]
  rw [hdeg, hd]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity)]
  simp only [← Real.rpow_natCast_mul (abs_nonneg (_ : ℝ))]
  congr 2 <;> field_simp

section Sup

open IntermediateField

variable {L : Type*} [Field L] [NumberField L] {K F : IntermediateField ℚ L}

/-- The absolute discriminant of a compositum of fields with coprime discriminants is the
product of the two absolute discriminants raised to the opposite degrees, if the first field
is Galois over `ℚ`. The ambient number field need not be the compositum. -/
theorem natAbs_discr_sup_of_isCoprime_discr [IsGalois ℚ K]
    (hcop : IsCoprime (discr K) (discr F)) :
    (discr (K ⊔ F : IntermediateField ℚ L)).natAbs =
      (discr K).natAbs ^ finrank ℚ F * (discr F).natAbs ^ finrank ℚ K := by
  let K' := restrict (le_sup_left : K ≤ K ⊔ F)
  let F' := restrict (le_sup_right : F ≤ K ⊔ F)
  let eK : K ≃ₐ[ℚ] K' := restrictAlgEquiv _
  let eF : F ≃ₐ[ℚ] F' := restrictAlgEquiv _
  have : IsGalois ℚ K' := IsGalois.of_algEquiv eK
  have hK := _root_.NumberField.discr_eq_discr_of_algEquiv K eK
  have hF := _root_.NumberField.discr_eq_discr_of_algEquiv F eF
  have hc : IsCoprime (discr K') (discr F') := hK ▸ hF ▸ hcop
  have hd := _root_.NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow
    (↥(K ⊔ F)) K' F'
    (_root_.NumberField.linearDisjoint_of_isGalois_isCoprime_discr (↥(K ⊔ F)) K' F' hc)
    (by rw [← lift_inj, lift_sup, lift_restrict, lift_restrict, lift_top])
    (_root_.NumberField.isCoprime_differentIdeal_of_isCoprime_discr (↥(K ⊔ F)) hc)
  rwa [← hK, ← hF, ← eK.toLinearEquiv.finrank_eq, ← eF.toLinearEquiv.finrank_eq] at hd

/-- The root discriminant on the compositum of intermediate fields of coprime discriminants
is multiplicative if the first field is Galois over `ℚ`. -/
theorem rootDiscr_sup_eq_mul_of_isCoprime_discr [IsGalois ℚ K]
    (hcop : IsCoprime (discr K) (discr F)) :
    rootDiscr (K ⊔ F : IntermediateField ℚ L) = rootDiscr K * rootDiscr F := by
  let eK := restrictAlgEquiv (le_sup_left : K ≤ K ⊔ F)
  let eF := restrictAlgEquiv (le_sup_right : F ≤ K ⊔ F)
  have := IsGalois.of_algEquiv eK
  rw [eK.toRingEquiv.rootDiscr_eq, eF.toRingEquiv.rootDiscr_eq]
  have hK := _root_.NumberField.discr_eq_discr_of_algEquiv K eK
  have hF := _root_.NumberField.discr_eq_discr_of_algEquiv F eF
  exact rootDiscr_eq_mul_of_isCoprime_discr
    (by rw [← lift_inj, lift_sup, lift_restrict, lift_restrict, lift_top]) (hK ▸ hF ▸ hcop)

end Sup

end TauCeti.NumberField
