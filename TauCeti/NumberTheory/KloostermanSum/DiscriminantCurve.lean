/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Separable.Comp
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The discriminant model for the untwisted Kloosterman curve

Completing the square in the invertible coordinate of `a x + b / x = h(y)` gives the
double cover `z² = h(y)² − 4ab`. For the Artin–Schreier choice `h(y) = y^q − y`
its defining polynomial is squarefree in odd characteristic dividing `q` when both pole
coefficients are nonzero.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] [NeZero (2 : F)]

/-- Over a field of characteristic different from two, the two-pole curve with simple
poles is isomorphic on affine points to its discriminant double cover. The function
on the other coordinate is arbitrary. -/
def unitMulAddDivEquivSqEqSqSubMul {Y : Type*} (a b : Fˣ) (h : Y → F) :
    {p : Fˣ × Y // h p.2 = (a : F) * p.1 + (b : F) / p.1} ≃
      {p : Y × F // p.2 ^ 2 = (h p.1) ^ 2 - 4 * (a : F) * b} where
  toFun p := ⟨(p.val.2, 2 * (a : F) * p.val.1 - h p.val.2), by
    obtain ⟨⟨x, y⟩, hx⟩ := p
    dsimp at hx ⊢
    have he : (a : F) * (x * x) + (-h y) * x + b = 0 := by
      rw [hx]
      field_simp
      ring
    simpa only [discrim, neg_sq, sub_eq_add_neg] using (discrim_eq_sq_of_quadratic_eq_zero he).symm⟩
  invFun p :=
    let x := (h p.val.1 + p.val.2) / (2 * (a : F))
    have hd : discrim (a : F) (-h p.val.1) (b : F) = p.val.2 * p.val.2 := by
      simpa only [discrim, neg_sq, ← sq] using p.property.symm
    have he : (a : F) * (x * x) + (-h p.val.1) * x + b = 0 :=
      (quadratic_eq_zero_iff a.ne_zero hd x).2 (Or.inl (by simp only [neg_neg, x]))
    have hx : x ≠ 0 := by
      intro hx
      simp [hx] at he
    ⟨(Units.mk0 x hx, p.val.1), by
      simp only [Units.val_mk0]
      field_simp [hx]
      linear_combination -he⟩
  left_inv p := by
    obtain ⟨⟨x, y⟩, hx⟩ := p
    apply Subtype.ext
    refine Prod.ext (Units.ext ?_) rfl
    dsimp only [Units.val_mk0]
    field_simp
    ring
  right_inv p := by
    obtain ⟨⟨y, z⟩, hz⟩ := p
    apply Subtype.ext
    refine Prod.ext rfl ?_
    dsimp only [Units.val_mk0]
    field_simp
    ring

/-- The forward coordinates are the base point and the square root of the discriminant. -/
@[simp] theorem unitMulAddDivEquivSqEqSqSubMul_apply_val {Y : Type*} (a b : Fˣ) (h : Y → F)
    (p : {p : Fˣ × Y // h p.2 = (a : F) * p.1 + (b : F) / p.1}) :
    (unitMulAddDivEquivSqEqSqSubMul a b h p).val =
      (p.val.2, 2 * (a : F) * p.val.1 - h p.val.2) := (rfl)

/-- The inverse reconstructs the invertible coordinate by division by `2a`. -/
@[simp] theorem unitMulAddDivEquivSqEqSqSubMul_symm_apply_fst {Y : Type*} (a b : Fˣ) (h : Y → F)
    (p : {p : Y × F // p.2 ^ 2 = (h p.1) ^ 2 - 4 * (a : F) * b}) :
    (((unitMulAddDivEquivSqEqSqSubMul a b h).symm p).val.1 : F) =
      (h p.val.1 + p.val.2) / (2 * (a : F)) := (rfl)

/-- The inverse preserves the base coordinate. -/
@[simp] theorem unitMulAddDivEquivSqEqSqSubMul_symm_apply_snd {Y : Type*} (a b : Fˣ) (h : Y → F)
    (p : {p : Y × F // p.2 ^ 2 = (h p.1) ^ 2 - 4 * (a : F) * b}) :
    ((unitMulAddDivEquivSqEqSqSubMul a b h).symm p).val.2 = p.val.1 := (rfl)

open Polynomial

/-- The discriminant of the Artin–Schreier double cover is separable in characteristic
different from two when `q` vanishes in the field and both pole coefficients are nonzero. -/
theorem separable_X_pow_sub_X_sq_sub_C (a b : Fˣ) {q : ℕ} (hq : (q : F) = 0) :
    (((X ^ q - X) ^ 2 - C (4 * (a : F) * b)) : F[X]).Separable := by
  have hfour : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num1]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  exact separable_X_pow_sub_X_pow_sub_C (NeZero.ne (2 : F)) hq
    (mul_ne_zero (mul_ne_zero hfour a.ne_zero) b.ne_zero)

end TauCeti
