/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.FieldTheory.IntermediateField.Lift
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# Root discriminants of composita

Taking degree-normalized roots of Mathlib's absolute-discriminant formula
`NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow` gives a product
formula for root discriminants. Coprime discriminants give the linear disjointness
required by that formula when one of the two fields is Galois. The linear disjointness
criterion and the product formulas for intermediate fields apply even in an infinite
ambient extension of `ℚ`: Mathlib's discriminant theorems are applied inside the compositum.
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

variable {L : Type*} [Field L] [CharZero L] {K F : IntermediateField ℚ L}
  [NumberField K] [NumberField F]

/-- Coprimality of the discriminants is unchanged when the two fields are viewed inside
another intermediate field containing them. -/
private theorem isCoprime_discr_restrict {M : IntermediateField ℚ L} [NumberField M]
    (hK : K ≤ M) (hF : F ≤ M) (hcop : IsCoprime (discr K) (discr F)) :
    IsCoprime (discr (restrict hK)) (discr (restrict hF)) := by
  rw [← _root_.NumberField.discr_eq_discr_of_algEquiv K (restrictAlgEquiv hK),
    ← _root_.NumberField.discr_eq_discr_of_algEquiv F (restrictAlgEquiv hF)]
  exact hcop

/-- Number fields in a common overfield are linearly disjoint over `ℚ` if the first is Galois
and their discriminants are coprime. The overfield need not be a number field. -/
theorem _root_.IntermediateField.linearDisjoint_of_isCoprime_discr
    (K F : IntermediateField ℚ L) [NumberField K] [NumberField F] [IsGalois ℚ K]
    (hcop : IsCoprime (discr K) (discr F)) : K.LinearDisjoint F := by
  let M : IntermediateField ℚ L := K ⊔ F
  have : NumberField M := _root_.NumberField.of_module_finite ℚ M
  have hK : K ≤ M := le_sup_left
  have hF : F ≤ M := le_sup_right
  have : IsGalois ℚ (restrict hK) := IsGalois.of_algEquiv (restrictAlgEquiv hK)
  have hld := _root_.NumberField.linearDisjoint_of_isGalois_isCoprime_discr M _ _
    (isCoprime_discr_restrict hK hF hcop)
  rw [← lift_restrict hK, ← lift_restrict hF]
  exact hld.map M.val

/-- The absolute discriminant of a compositum of fields with coprime discriminants is the
product of the two absolute discriminants raised to the opposite degrees, if the first field
is Galois over `ℚ`. Only the component fields need to be number fields. -/
theorem natAbs_discr_sup_of_isCoprime_discr [IsGalois ℚ K]
    (hcop : IsCoprime (discr K) (discr F)) :
    haveI : NumberField (K ⊔ F : IntermediateField ℚ L) :=
      _root_.NumberField.of_module_finite ℚ _
    (discr (K ⊔ F : IntermediateField ℚ L)).natAbs =
      (discr K).natAbs ^ finrank ℚ F * (discr F).natAbs ^ finrank ℚ K := by
  let M : IntermediateField ℚ L := K ⊔ F
  have : NumberField M := _root_.NumberField.of_module_finite ℚ M
  have hK : K ≤ M := le_sup_left
  have hF : F ≤ M := le_sup_right
  let eK := restrictAlgEquiv hK
  let eF := restrictAlgEquiv hF
  have : IsGalois ℚ (restrict hK) := IsGalois.of_algEquiv eK
  have hc := isCoprime_discr_restrict hK hF hcop
  have hd := _root_.NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow M
    (restrict hK) (restrict hF)
    (_root_.NumberField.linearDisjoint_of_isGalois_isCoprime_discr M _ _ hc)
    (restrict_sup_restrict_eq_top K F)
    (_root_.NumberField.isCoprime_differentIdeal_of_isCoprime_discr M hc)
  simpa only [← _root_.NumberField.discr_eq_discr_of_algEquiv K eK,
    ← _root_.NumberField.discr_eq_discr_of_algEquiv F eF,
    ← eK.toLinearEquiv.finrank_eq, ← eF.toLinearEquiv.finrank_eq] using hd

/-- The root discriminant on the compositum of intermediate fields of coprime discriminants
is multiplicative if the first field is Galois over `ℚ`. Only the component fields need to be
number fields. -/
theorem rootDiscr_sup_eq_mul_of_isCoprime_discr [IsGalois ℚ K]
    (hcop : IsCoprime (discr K) (discr F)) :
    haveI : NumberField (K ⊔ F : IntermediateField ℚ L) :=
      _root_.NumberField.of_module_finite ℚ _
    rootDiscr (K ⊔ F : IntermediateField ℚ L) = rootDiscr K * rootDiscr F := by
  let M : IntermediateField ℚ L := K ⊔ F
  have : NumberField M := _root_.NumberField.of_module_finite ℚ M
  have hK : K ≤ M := le_sup_left
  have hF : F ≤ M := le_sup_right
  let eK := restrictAlgEquiv hK
  let eF := restrictAlgEquiv hF
  have : IsGalois ℚ (restrict hK) := IsGalois.of_algEquiv eK
  rw [eK.toRingEquiv.rootDiscr_eq, eF.toRingEquiv.rootDiscr_eq]
  exact rootDiscr_eq_mul_of_isCoprime_discr (restrict_sup_restrict_eq_top K F)
    (isCoprime_discr_restrict hK hF hcop)

end Sup

end TauCeti.NumberField
