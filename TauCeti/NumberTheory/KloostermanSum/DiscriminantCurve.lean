/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import TauCeti.Algebra.Polynomial.SeparableComp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The discriminant model for the untwisted Kloosterman curve

Completing the square in the invertible coordinate of `a x + b / x = h(y)` gives the
double cover `z² = h(y)² − 4ab`. For the Artin–Schreier choice `h(y) = y^q − y`
its defining polynomial is squarefree in odd characteristic.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] [NeZero (2 : F)]

/-- Solving for the unit coordinate from a square root of the discriminant. -/
private theorem discrimRoot_quadratic (a b : Fˣ) (t z : F)
    (hz : z ^ 2 = t ^ 2 - 4 * (a : F) * b) :
    let x := (t + z) / (2 * (a : F))
    (a : F) * (x * x) + (-t) * x + b = 0 := by
  apply (quadratic_eq_zero_iff_discrim_eq_sq a.ne_zero _).mpr
  simp only [discrim, neg_sq]
  rw [← hz]
  congr 1
  field_simp
  ring

/-- Over a field of characteristic different from two, the two-pole curve with simple
poles is isomorphic on affine points to its discriminant double cover. The function
on the other coordinate is arbitrary. -/
def kloostermanCurveEquivDiscriminant {Y : Type*} (a b : Fˣ) (h : Y → F) :
    {p : Fˣ × Y // h p.2 = (a : F) * p.1 + (b : F) / p.1} ≃
      {p : Y × F // p.2 ^ 2 = (h p.1) ^ 2 - 4 * (a : F) * b} where
  toFun p := ⟨(p.val.2, 2 * (a : F) * p.val.1 - h p.val.2), by
    obtain ⟨⟨x, y⟩, hx⟩ := p
    dsimp at hx ⊢
    rw [hx]
    field_simp
    ring⟩
  invFun p := by
    obtain ⟨⟨y, z⟩, hz⟩ := p
    let x := (h y + z) / (2 * (a : F))
    have hx : (a : F) * (x * x) + (-h y) * x + b = 0 := discrimRoot_quadratic a b _ _ hz
    have hne : x ≠ 0 := by
      intro he
      simp [he] at hx
    refine ⟨(Units.mk0 x hne, y), ?_⟩
    change h y = (a : F) * x + (b : F) / x
    field_simp
    linear_combination -hx
  left_inv p := by
    obtain ⟨⟨x, y⟩, hx⟩ := p
    apply Subtype.ext
    refine Prod.ext (Units.ext ?_) rfl
    change (h y + (2 * (a : F) * x - h y)) / (2 * (a : F)) = x
    field_simp
    ring
  right_inv p := by
    obtain ⟨⟨y, z⟩, hz⟩ := p
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change 2 * (a : F) * ((h y + z) / (2 * (a : F))) - h y = z
    field_simp
    ring

open Polynomial

/-- The discriminant of the Artin–Schreier double cover is separable whenever `q`
vanishes in the field and its two pole coefficients are nonzero. -/
theorem separable_kloostermanCurve_discriminant (a b : Fˣ) {q : ℕ} (hq : (q : F) = 0) :
    (((X ^ q - X) ^ 2 - C (4 * (a : F) * b)) : F[X]).Separable := by
  have hfour : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num1]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  have hs := separable_X_pow_sub_C (n := 2) (4 * (a : F) * b) (NeZero.ne (2 : F))
    (mul_ne_zero (mul_ne_zero hfour a.ne_zero) b.ne_zero)
  simpa using hs.comp_X_pow_sub_X_of_natCast_eq_zero hq

end TauCeti
