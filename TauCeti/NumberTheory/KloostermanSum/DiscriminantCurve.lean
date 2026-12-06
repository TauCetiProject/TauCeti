/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.SeparableComp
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

/-- Solving for the unit coordinate from a square root of the discriminant. -/
private theorem discrimRoot_quadratic (a b : Fˣ) (t z : F)
    (hz : z ^ 2 = t ^ 2 - 4 * (a : F) * b) :
    let x := (t + z) / (2 * (a : F))
    (a : F) * (x * x) + (-t) * x + b = 0 := by
  dsimp
  field_simp
  linear_combination hz

private theorem discrimRoot_ne_zero (a b : Fˣ) (t z : F)
    (hz : z ^ 2 = t ^ 2 - 4 * (a : F) * b) : (t + z) / (2 * (a : F)) ≠ 0 := by
  intro h
  have he := discrimRoot_quadratic a b t z hz
  simp [h] at he

/-- Over a field of characteristic different from two, the two-pole curve with simple
poles is isomorphic on affine points to its discriminant double cover. The function
on the other coordinate is arbitrary. -/
def unitMulAddDivEquivSqEqSqSubMul {Y : Type*} (a b : Fˣ) (h : Y → F) :
    {p : Fˣ × Y // h p.2 = (a : F) * p.1 + (b : F) / p.1} ≃
      {p : Y × F // p.2 ^ 2 = (h p.1) ^ 2 - 4 * (a : F) * b} where
  toFun p := ⟨(p.val.2, 2 * (a : F) * p.val.1 - h p.val.2), by
    obtain ⟨⟨x, y⟩, hx⟩ := p
    dsimp at hx ⊢
    rw [hx]
    field_simp
    ring⟩
  invFun p :=
    let x := (h p.val.1 + p.val.2) / (2 * (a : F))
    let hx : x ≠ 0 := discrimRoot_ne_zero a b (h p.val.1) p.val.2 p.property
    ⟨(Units.mk0 x hx, p.val.1), by
      simp only [Units.val_mk0]
      have he : (a : F) * (x * x) + (-h p.val.1) * x + b = 0 :=
        discrimRoot_quadratic a b (h p.val.1) p.val.2 p.property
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
  have hs := separable_X_pow_sub_C (n := 2) (4 * (a : F) * b) (NeZero.ne (2 : F))
    (mul_ne_zero (mul_ne_zero hfour a.ne_zero) b.ne_zero)
  simpa using hs.comp_X_pow_sub_X_of_natCast_eq_zero hq

end TauCeti
