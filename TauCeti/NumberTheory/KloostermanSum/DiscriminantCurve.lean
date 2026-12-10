/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.FieldTheory.Separable.Comp
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.FieldTheory.Finite.Stepanov.Kummer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The discriminant model for the untwisted Kloosterman curve

Completing the square in the invertible coordinate of `a x + b / x = h(y)` gives the
double cover `z² = h(y)² − 4ab`. For the Artin–Schreier choice `h(y) = y^q − y`
its defining polynomial is squarefree in odd characteristic dividing `q` when both pole
coefficients are nonzero. Over a finite field, Stepanov's bound for `y ^ d = f(x)` then shows
that the curve `y ^ q - y = a z + b / z` has `#E - 1 + O(√#E)` points `(z, y)` with `z ≠ 0`,
with an implied constant depending only on `q`. This is the point count that Weil's bound for
Kloosterman sums needs.

## References

* S. A. Stepanov, *On the number of points of a hyperelliptic curve over a finite prime field*,
  Izv. Akad. Nauk SSSR Ser. Mat. 33 (1969), 1171–1181.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53 (2004),
  §11.7.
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

open Finset in
/-- **Stepanov's bound for the simple-pole Kloosterman curve.** Let `E` be a finite field of
characteristic different from two, let `q` vanish in `E`, and let `a, b ∈ E` be nonzero.
The number of points `(z, y) ∈ Eˣ × E` of `y ^ q - y = a z + b / z` differs from `#E - 1` by at
most `(40 q + 25) √#E`. -/
theorem abs_natCard_pow_sub_eq_mul_add_div_sub_le {E : Type*} [Field E] [Finite E]
    [NeZero (2 : E)] {q : ℕ} (hq : (q : E) = 0) {a b : E} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    |(Nat.card {p : Eˣ × E // p.2 ^ q - p.2 = a * p.1 + b / p.1} : ℝ) - (Nat.card E - 1)| ≤
      (40 * q + 25) * √(Nat.card E) := by
  classical
  let := Fintype.ofFinite E
  -- For `q = 0` each `z` determines `y = 1 - a z - b / z`, so there are exactly `#E - 1` points.
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · have e : {p : Eˣ × E // p.2 ^ 0 - p.2 = a * p.1 + b / p.1} ≃ Eˣ :=
      { toFun p := p.val.1
        invFun z := ⟨(z, 1 - a * z - b / z), by ring⟩
        left_inv p := Subtype.ext (Prod.ext rfl (by linear_combination p.property))
        right_inv _ := rfl }
    rw [Nat.card_congr e, Nat.card_units, Nat.cast_sub Nat.card_pos, Nat.cast_one, sub_self,
      abs_zero]
    positivity
  set f : E[X] := (X ^ q - X) ^ 2 - C (4 * a * b) with hf
  -- `q ≠ 1` because `q` vanishes in `E`, so `f` has degree `2 q > 0`.
  have hq1 : 1 < q := by
    rcases Nat.lt_or_ge 1 q with h | h
    · exact h
    · obtain rfl : q = 1 := by omega
      exact absurd hq (by simp)
  have hdeg : f.natDegree = 2 * q := by
    rw [hf, natDegree_sub_C, natDegree_pow, natDegree_X_pow_sub_X hq1]
  -- `f` is separable, hence not a scalar multiple of a proper power.
  have hsep : f.Separable := separable_X_pow_sub_X_sq_sub_C (Units.mk0 a ha) (Units.mk0 b hb) hq
  have hpow (c : E) (h : E[X]) (ℓ : ℕ) (hℓ : 1 < ℓ) (_ : ℓ ∣ (Nat.card E - 1).gcd 2) :
      f ≠ C c * h ^ ℓ := by
    intro hfc
    have hh : IsUnit h := hsep.squarefree h <| hfc ▸
      dvd_mul_of_dvd_right ((sq h).symm ▸ pow_dvd_pow h hℓ) _
    have : f.natDegree ≤ 0 := hfc ▸ (natDegree_C_mul_le _ _).trans
      ((natDegree_pow_le).trans (by rw [natDegree_eq_zero_of_isUnit hh, mul_zero]))
    omega
  have hkummer := abs_card_filter_pow_eq_eval_sub_le two_ne_zero hpow
  -- Completing the square identifies the curve with the double cover `w² = f(y)`.
  have hcount : Nat.card {p : Eˣ × E // p.2 ^ q - p.2 = a * p.1 + b / p.1} =
      #{z : E × E | z.2 ^ 2 = f.eval z.1} := by
    have e := unitMulAddDivEquivSqEqSqSubMul (Units.mk0 a ha) (Units.mk0 b hb)
      fun y : E ↦ y ^ q - y
    simp only [Units.val_mk0] at e
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [hf, mul_assoc]
  rw [hcount]
  rw [hdeg] at hkummer
  have h1 : (1 : ℝ) ≤ √(Nat.card E) := Real.one_le_sqrt.2 (by exact_mod_cast Nat.card_pos)
  have habs := abs_add_le ((#{z : E × E | z.2 ^ 2 = f.eval z.1} : ℝ) - Nat.card E) 1
  rw [show (#{z : E × E | z.2 ^ 2 = f.eval z.1} : ℝ) - Nat.card E + 1 =
    (#{z : E × E | z.2 ^ 2 = f.eval z.1} : ℝ) - (Nat.card E - 1) by ring, abs_one] at habs
  push_cast at hkummer
  nlinarith

end TauCeti
