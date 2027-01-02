/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

/-!
# Complex roots of real biquadratic equations

This file describes the complex roots of a monic real biquadratic equation
`z⁴ + b z² + c = 0` according to the sign of the quadratic discriminant `b² - 4 c`:

* `TauCeti.exists_mul_I_iff_pow_four_add_mul_sq_add_eq_zero`: when `0 < b`, `0 < c`, and
  `4 c < b²`, the four roots are distinct nonzero purely imaginary numbers `±ω₁ i`, `±ω₂ i`
  with `0 < ω₂ < ω₁`.
* `TauCeti.exists_add_mul_I_iff_pow_four_add_mul_sq_add_eq_zero`: when `b² < 4 c`, the four
  roots form a symmetric quartet `±α ± β i` off both axes, with `0 < α` and `0 < β`.
* `TauCeti.pow_four_add_mul_sq_add_eq_zero_iff_of_sq_eq_four_mul`: at the critical boundary
  `b² = 4 c` with `0 ≤ b`, the roots are `±√(b / 2) i`.
-/

public section

namespace TauCeti

/-- When `0 < b`, `0 < c`, and `4 c < b²`, the complex roots of `z⁴ + b z² + c = 0` are four
distinct nonzero purely imaginary numbers `±ω₁ i`, `±ω₂ i` with `0 < ω₂ < ω₁`. -/
theorem exists_mul_I_iff_pow_four_add_mul_sq_add_eq_zero {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 4 * c < b ^ 2) :
    ∃ ω₁ ω₂ : ℝ, 0 < ω₂ ∧ ω₂ < ω₁ ∧
      ∀ z : ℂ, z ^ 4 + (b : ℂ) * z ^ 2 + (c : ℂ) = 0 ↔
        z = (ω₁ : ℂ) * Complex.I ∨ z = -(ω₁ : ℂ) * Complex.I ∨
          z = (ω₂ : ℂ) * Complex.I ∨ z = -(ω₂ : ℂ) * Complex.I := by
  have hsD : 0 < √(b ^ 2 - 4 * c) := Real.sqrt_pos.2 (by linarith)
  have hsDlt : √(b ^ 2 - 4 * c) < b := by rw [Real.sqrt_lt' hb]; linarith
  refine ⟨√((b + √(b ^ 2 - 4 * c)) / 2), √((b - √(b ^ 2 - 4 * c)) / 2),
    Real.sqrt_pos.2 (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith), fun z ↦ ?_⟩
  set ω₁ := √((b + √(b ^ 2 - 4 * c)) / 2)
  set ω₂ := √((b - √(b ^ 2 - 4 * c)) / 2)
  have hsc : (ω₁ : ℂ) ^ 2 + (ω₂ : ℂ) ^ 2 = (b : ℂ) := by
    exact_mod_cast (show ω₁ ^ 2 + ω₂ ^ 2 = b by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring)
  have hpc : (ω₁ : ℂ) ^ 2 * (ω₂ : ℂ) ^ 2 = (c : ℂ) := by
    exact_mod_cast (show ω₁ ^ 2 * ω₂ ^ 2 = c by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ b ^ 2 - 4 * c)])
  rw [show z ^ 4 + (b : ℂ) * z ^ 2 + (c : ℂ) =
      (z - (ω₁ : ℂ) * Complex.I) * (z + (ω₁ : ℂ) * Complex.I) *
        ((z - (ω₂ : ℂ) * Complex.I) * (z + (ω₂ : ℂ) * Complex.I)) by
    rw [← hsc, ← hpc]; ring_nf; simp [Complex.I_sq]]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, neg_mul]
  tauto

/-- When `b² < 4 c`, the complex roots of `z⁴ + b z² + c = 0` form a symmetric quartet
`±α ± β i` off both axes, with `0 < α` and `0 < β`. -/
theorem exists_add_mul_I_iff_pow_four_add_mul_sq_add_eq_zero {b c : ℝ} (hd : b ^ 2 < 4 * c) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∀ z : ℂ, z ^ 4 + (b : ℂ) * z ^ 2 + (c : ℂ) = 0 ↔
        z = (α : ℂ) + (β : ℂ) * Complex.I ∨ z = (α : ℂ) - (β : ℂ) * Complex.I ∨
          z = -(α : ℂ) + (β : ℂ) * Complex.I ∨ z = -(α : ℂ) - (β : ℂ) * Complex.I := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hlt : |b| < 2 * √c := by
    have hsq : |b| ^ 2 < (2 * √c) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hc.le]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hba := abs_lt.1 hlt
  have hpos1 : 0 < 2 * √c - b := by linarith [hba.right]
  have hpos2 : 0 < 2 * √c + b := by linarith [hba.left]
  refine ⟨√(2 * √c - b) / 2, √(2 * √c + b) / 2, by positivity, by positivity, fun z ↦ ?_⟩
  set α := √(2 * √c - b) / 2
  set β := √(2 * √c + b) / 2
  have ha : α ^ 2 = (2 * √c - b) / 4 := by rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hb' : β ^ 2 = (2 * √c + b) / 4 := by rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hdiff : (2 : ℂ) * ((β : ℂ) ^ 2 - (α : ℂ) ^ 2) = (b : ℂ) := by
    exact_mod_cast (show 2 * (β ^ 2 - α ^ 2) = b by linarith)
  have hsum : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) ^ 2 = (c : ℂ) := by
    exact_mod_cast (show (α ^ 2 + β ^ 2) ^ 2 = c by
      rw [show α ^ 2 + β ^ 2 = √c by linarith, Real.sq_sqrt hc.le])
  rw [show z ^ 4 + (b : ℂ) * z ^ 2 + (c : ℂ) =
      (z - ((α : ℂ) + (β : ℂ) * Complex.I)) * (z - ((α : ℂ) - (β : ℂ) * Complex.I)) *
        ((z - (-(α : ℂ) + (β : ℂ) * Complex.I)) *
          (z - (-(α : ℂ) - (β : ℂ) * Complex.I))) by
    rw [← hdiff, ← hsum]; ring_nf; simp [Complex.I_sq]]
  simp only [mul_eq_zero, sub_eq_zero]
  tauto

/-- At the critical boundary `b² = 4 c` with `0 ≤ b`, the complex roots of `z⁴ + b z² + c = 0`
are `±√(b / 2) i`. -/
theorem pow_four_add_mul_sq_add_eq_zero_iff_of_sq_eq_four_mul {b c : ℝ}
    (hb : 0 ≤ b) (hd : b ^ 2 = 4 * c) (z : ℂ) :
    z ^ 4 + (b : ℂ) * z ^ 2 + (c : ℂ) = 0 ↔
      z = (√(b / 2) : ℂ) * Complex.I ∨ z = -(√(b / 2) : ℂ) * Complex.I := by
  have hc : (c : ℂ) = ((b : ℂ) / 2) ^ 2 := by
    exact_mod_cast (show c = (b / 2) ^ 2 by linarith)
  have hsq : ((√(b / 2) : ℂ) * Complex.I) ^ 2 = -((b : ℂ) / 2) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  rw [show z ^ 4 + (b : ℂ) * z ^ 2 + (c : ℂ) = (z ^ 2 + (b : ℂ) / 2) ^ 2 by rw [hc]; ring,
    sq_eq_zero_iff, ← eq_neg_iff_add_eq_zero, ← hsq, sq_eq_sq_iff_eq_or_eq_neg, neg_mul]

end TauCeti
