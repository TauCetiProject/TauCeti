/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.FieldTheory.IntermediateField.Lift

/-!
# Discriminants of composita

For coprime discriminants we also give the absolute-discriminant formula for a compositum
inside an arbitrary characteristic-zero overfield, without assuming it generates that overfield.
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

end TauCeti.NumberField

namespace IntermediateField

open NumberField

/-- Number fields in a common characteristic-zero overfield are linearly disjoint if
one is Galois over `ℚ` and their discriminants are coprime. The overfield need not be finite. -/
theorem linearDisjoint_of_isCoprime_discr {L : Type*} [Field L] [CharZero L]
    (A B : IntermediateField ℚ L) [NumberField A] [NumberField B] [IsGalois ℚ A]
    (h : IsCoprime (discr A) (discr B)) : A.LinearDisjoint B := by
  let C : IntermediateField ℚ L := A ⊔ B
  have : NumberField C := { to_finiteDimensional := finiteDimensional_sup A B }
  have hA : A ≤ C := le_sup_left
  have hB : B ≤ C := le_sup_right
  have : IsGalois ℚ (restrict hA) := IsGalois.of_algEquiv (restrictAlgEquiv hA)
  have hc : IsCoprime (discr (restrict hA)) (discr (restrict hB)) := by
    simpa only [← discr_eq_discr_of_algEquiv A (restrictAlgEquiv hA),
      ← discr_eq_discr_of_algEquiv B (restrictAlgEquiv hB)] using h
  have hld := NumberField.linearDisjoint_of_isGalois_isCoprime_discr (L := C) _ _ hc
  rw [← lift_restrict hA, ← lift_restrict hB]
  exact hld.map C.val

/-- For two number fields in a common overfield with coprime discriminants, one Galois,
the absolute discriminant of their compositum is the product of the two absolute
 discriminants, each raised to the degree of the other field. -/
theorem natAbs_discr_sup_eq_of_isCoprime_discr {L : Type*} [Field L] [CharZero L]
    (A B : IntermediateField ℚ L) [NumberField A] [NumberField B] [IsGalois ℚ A]
    (h : IsCoprime (discr A) (discr B)) :
    haveI : NumberField (A ⊔ B : IntermediateField ℚ L) :=
      { to_finiteDimensional := finiteDimensional_sup A B }
    (discr (A ⊔ B : IntermediateField ℚ L)).natAbs =
      (discr A).natAbs ^ finrank ℚ B * (discr B).natAbs ^ finrank ℚ A := by
  let C : IntermediateField ℚ L := A ⊔ B
  have : NumberField C := { to_finiteDimensional := finiteDimensional_sup A B }
  have hA : A ≤ C := le_sup_left
  have hB : B ≤ C := le_sup_right
  let A' := restrict hA
  let B' := restrict hB
  let eA : A' ≃ₐ[ℚ] A := (restrictAlgEquiv hA).symm
  let eB : B' ≃ₐ[ℚ] B := (restrictAlgEquiv hB).symm
  have : IsGalois ℚ A' := IsGalois.of_algEquiv eA.symm
  have hdA := discr_eq_discr_of_algEquiv A' eA
  have hdB := discr_eq_discr_of_algEquiv B' eB
  have hc : IsCoprime (discr A') (discr B') := by simpa only [hdA, hdB] using h
  have htop : A' ⊔ B' = ⊤ := by
    rw [← restrict_sup hA hB]
    exact top_unique fun x _ ↦ (mem_restrict _ x).mpr x.property
  have hformula := natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow C A' B'
    (linearDisjoint_of_isGalois_isCoprime_discr (L := C) A' B' hc) htop
    (isCoprime_differentIdeal_of_isCoprime_discr C hc)
  simpa only [hdA, hdB, eA.toLinearEquiv.finrank_eq, eB.toLinearEquiv.finrank_eq] using hformula

end IntermediateField
