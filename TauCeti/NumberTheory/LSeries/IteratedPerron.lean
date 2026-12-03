/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The quadratic iterated Perron kernel

`TauCeti.integral_cpow_div_mul_add_one_mul_add_two` evaluates the order-two kernel by taking the
difference of two shifted first-order kernels evaluated by
`TauCeti.integral_cpow_div_mul_add_one`. At the ratio `y = x / n`, this gives
the quadratic weight for the iterated Perron formula for an `LSeries`.
-/

open Complex MeasureTheory Real

namespace TauCeti

/-- The quadratic Perron integrand is integrable on every line `Re s = c > 0` for `y ≥ 0`. -/
public theorem integrable_cpow_div_mul_add_one_mul_add_two {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((c : ℂ) + t * I) /
      (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) * ((c : ℂ) + t * I + 2))) := by
  have h := integrable_and_integral_norm_cpow_div_ascPochhammer_le 2 (by decide) hy
    hc (by linarith : 0 < c + 2) (le_abs_self c)
    (by simpa only [Nat.cast_ofNat] using le_abs_self (c + 2))
    (by
      intro k hk hk2
      obtain rfl : k = 1 := by omega
      have hk_bound : 1 ≤ c + (↑(1 : ℕ) : ℝ) := by
        simp only [Nat.cast_one]
        linarith
      exact hk_bound.trans (le_abs_self _))
  simpa [ascPochhammer_succ_eval, ascPochhammer_zero, mul_comm, mul_left_comm, mul_assoc] using h.1

/-- The absolutely convergent order-two Perron integral on `Re s = c > 0` is the
quadratic cutoff `(max (y - 1) 0)^2 / (2 * y^2)` for `0 ≤ y`. The real-height
parametrization cancels the factor `I` in the contour normalization.
See Kedlaya, *Notes on analytic number theory*, Exercise 1.6.6. -/
public theorem integral_cpow_div_mul_add_one_mul_add_two {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) /
      (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) * ((c : ℂ) + t * I + 2))) =
      (((max (y - 1) 0) ^ 2 / (2 * y ^ 2) : ℝ) : ℂ) := by
  rcases hy.eq_or_lt with rfl | hy
  · have hs (t : ℝ) : ((c : ℂ) + t * I) ≠ 0 := Complex.ne_zero_of_re_pos (by simpa using hc)
    simp [Complex.zero_cpow (hs _)]
  let f (d t : ℝ) : ℂ :=
    (y : ℂ) ^ ((d : ℂ) + t * I) / (((d : ℂ) + t * I) * ((d : ℂ) + t * I + 1))
  have hInt {d : ℝ} (hd : 0 < d) : Integrable (f d) := by
    have h := integrable_and_integral_norm_cpow_div_ascPochhammer_le 1 le_rfl hy.le hd
      (by linarith : 0 < d + 1) (le_abs_self d)
      (by simpa only [Nat.cast_one] using le_abs_self (d + 1)) (by omega)
    simpa [f, ascPochhammer_succ_eval, ascPochhammer_zero, mul_comm, add_comm] using h.1
  have hShift : 0 < c + 1 := by linarith
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hSplit (t : ℝ) :
      (y : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) * ((c : ℂ) + t * I + 2)) =
      (2 : ℂ)⁻¹ * (f c t - (y : ℂ)⁻¹ * f (c + 1) t) := by
    set s : ℂ := (c : ℂ) + t * I with hsdef
    have hs (n : ℕ) : s + n ≠ 0 := by
      intro h
      have hre : c + (n : ℝ) = 0 := by simpa [s] using congrArg Complex.re h
      exact (add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg n)).ne' hre
    have hcast : ((↑(c + 1) : ℂ) + t * I) = s + 1 := by push_cast; dsimp [s]; ring
    simp only [f, hcast, ← hsdef, cpow_add_one_of_ne_zero hyC, add_assoc s 1 1,
      one_add_one_eq_two]
    have hs0 : s ≠ 0 := by simpa using hs 0
    have hs1 : s + 1 ≠ 0 := by simpa using hs 1
    have hs2 : s + 2 ≠ 0 := by simpa using hs 2
    field [hyC, hs0, hs1, hs2]
  have hmax : max (y - 1) 0 / y = max (1 - y⁻¹) 0 := by
    rw [← max_div_div_right hy.le, sub_div, div_self hy.ne', one_div, zero_div]
  have hweight : (max (y - 1) 0) ^ 2 / (2 * y ^ 2) =
      (1 - y⁻¹) * max (1 - y⁻¹) 0 / 2 := by
    rw [mul_comm (2 : ℝ), ← div_div, ← div_pow, hmax]
    rcases le_total (1 - y⁻¹) 0 with h | h
    · simp [max_eq_right h]
    · rw [max_eq_left h, pow_two]
  simp_rw [hSplit]
  rw [integral_const_mul, integral_sub (hInt hc) ((hInt hShift).const_mul _),
    integral_const_mul]
  simp only [f, integral_cpow_div_mul_add_one hc hy, integral_cpow_div_mul_add_one hShift hy]
  rw [hweight]
  push_cast
  field_simp

end TauCeti
