/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The sinc function: smoothness, nonnegativity and the scaled function `t ↦ t sinc (ω t)`

`sinc` is real analytic, hence smooth, since it is the slope `dslope sin 0` of the analytic
function `sin`. Away from the origin its derivative is `cos x / x - sin x / x²`
(`Real.hasDerivAt_sinc_of_ne_zero`).

`sinc` is nonnegative on `[-π, π]`, complementing Mathlib's `Real.sinc_pos` on `(-π, π)`, is at
least `2 / π` on `[-π / 2, π / 2]` by Jordan's inequality (`Real.two_div_pi_le_sinc`), and its
square has the integrable majorant `2 / (1 + x²)` (`Real.sinc_sq_le_two_div_one_add_sq`). Near
zero it is quadratically close to one, `|sinc x - 1| ≤ x² / 6`, and it factors the remainder of
the cosine, `1 - cos x = (x² / 2) sinc (x / 2)²`. Consequently `sinc x` is at least `23 / 24`
while `|x| ≤ 1 / 2` (`TauCeti.le_sinc_of_abs_le_half`). At the half-integers,
`|sinc (π (1 / 2 + m))| = (2 / π) |2 m + 1|⁻¹` (`Real.abs_sinc_pi_mul_one_half_add_intCast`), so
`sinc (π (1 / 2 + m)) ^ 2 = (2 / π) ^ 2 / (2 m + 1) ^ 2`
(`Real.sinc_pi_mul_one_half_add_intCast_sq`), and at the nonzero integers `sinc (π m) = 0`
(`Real.sinc_pi_mul_intCast`).

Since `cos (π x / 2)` vanishes at `x = ±1`, `sin (π x / 2)² - 1 = -cos (π x / 2)²` is the product
of `x² - 1` with the continuous function `(π / 2)² sinc (π (1 - x) / 2) sinc (π (1 + x) / 2)`
(`Real.mul_self_sin_pi_mul_div_two_sub_one`).

For `ω ≠ 0` the function `t ↦ t sinc (ω t)` is `t ↦ sin (ω t) / ω`, and for `ω = 0` it is the
identity. Either way its derivative is `t ↦ cos (ω t)`, so it is the solution of
`f'' = -ω² f` with `f 0 = 0` and `f' 0 = 1`, uniformly in the frequency `ω`, including the
degenerate frequency `0`. Together with `t ↦ cos (ω t)` it satisfies the subtraction formulas of
`sin` and `cos` (`Real.sub_mul_sinc_sub_mul`, `Real.cos_sub_mul`), again for every `ω`.

For each frequency `a`, the function `t ↦ sin (a * t) / t` is interval-integrable because
it agrees almost everywhere with `t ↦ a * sinc (a * t)`.

On `(0, π / 2]`, `1 / sin x ≤ 1 / x + π² / 24` (`Real.inv_sin_le_inv_add`), since
`1 - sinc x ≤ x² / 6` and `sinc x ≥ 2 / π` there; it bounds the Dirichlet kernel by its sinc
approximation.
-/

public section

open MeasureTheory

namespace Real

/-- The function `sinc` is real analytic at every point, including the origin. -/
@[fun_prop]
theorem analyticAt_sinc (x : ℝ) : AnalyticAt ℝ sinc x := by
  simpa only [sinc_eq_dslope] using (analyticAt_sin (x := x)).dslope 0

/-- The function `sinc` is smooth, indeed analytic. -/
@[fun_prop]
theorem contDiff_sinc {n : WithTop ℕ∞} : ContDiff ℝ n sinc :=
  AnalyticOnNhd.contDiff fun x _ => analyticAt_sinc x

/-- `x sinc x = sin x` for every real `x`, including `x = 0`. -/
@[simp]
theorem mul_sinc (x : ℝ) : x * sinc x = sin x := by
  simpa [sinc_eq_dslope] using sub_smul_dslope sin 0 x

/-- Away from the origin, the derivative of `sinc` is `cos x / x - sin x / x²`. -/
theorem hasDerivAt_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sinc (cos x / x - sin x / x ^ 2) x := by
  have hd : HasDerivAt (fun t : ℝ => sin t / t) (cos x / x - sin x / x ^ 2) x := by
    refine ((hasDerivAt_sin x).fun_div (hasDerivAt_id' x) hx).congr_deriv ?_
    field_simp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with t ht
  exact sinc_of_ne_zero ht

/-- Away from the origin, `sinc` is strictly less than one. -/
theorem sinc_lt_one {x : ℝ} (hx : x ≠ 0) : sinc x < 1 := by
  refine (le_abs_self _).trans_lt ?_
  rw [sinc_of_ne_zero hx, abs_div, div_lt_one (abs_pos.mpr hx)]
  exact abs_sin_lt_abs hx

/-- The bound `sinc² x ≤ 2 / (1 + x²)`, from `sinc² ≤ 1` and `x² sinc² x = sin² x ≤ 1`. -/
theorem sinc_sq_le_two_div_one_add_sq (x : ℝ) : sinc x ^ 2 ≤ 2 / (1 + x ^ 2) := by
  have h1 : sinc x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one x)
  have h2 : (x * sinc x) ^ 2 ≤ 1 := by rw [mul_sinc]; exact sin_sq_le_one x
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- For `ω ≠ 0`, `t sinc (ω t) = sin (ω t) / ω`. -/
theorem mul_sinc_mul_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    t * sinc (ω * t) = sin (ω * t) / ω := by
  rw [eq_div_iff hω, ← mul_sinc]
  ring

/-- The function `t ↦ sin (a * t) / t` is integrable on every finite interval. -/
theorem intervalIntegrable_sin_mul_div (a x y : ℝ) :
    IntervalIntegrable (fun t ↦ sin (a * t) / t) volume x y := by
  have hcont : Continuous fun t : ℝ ↦ a * sinc (a * t) := by fun_prop
  refine (hcont.intervalIntegrable x y).congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
  simpa only [mul_comm a t] using mul_sinc_mul_of_ne_zero (by simpa using ht) a

/-- The derivative of `t ↦ t sinc (ω t)` is `cos (ω t)`, for every frequency `ω`. -/
theorem hasDerivAt_mul_sinc_mul (ω t : ℝ) :
    HasDerivAt (fun s ↦ s * sinc (ω * s)) (cos (ω * t)) t := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simpa using hasDerivAt_id' t
  · simp_rw [mul_sinc_mul_of_ne_zero hω]
    convert ((hasDerivAt_id' t).const_mul ω).sin.div_const ω using 1
    field_simp

/-- `sin (π x / 2)² - 1 = (π / 2)² sinc (π (1 - x) / 2) sinc (π (1 + x) / 2) (x² - 1)`: the defect
`sin (π x / 2)² - 1` is a continuous function of `x` times `x² - 1`, because `cos (π x / 2)` is
both `sin (π (1 - x) / 2)` and `sin (π (1 + x) / 2)`. -/
theorem mul_self_sin_pi_mul_div_two_sub_one (x : ℝ) :
    sin (π * x / 2) * sin (π * x / 2) - 1 =
      (π / 2) ^ 2 * sinc (π * (1 - x) / 2) * sinc (π * (1 + x) / 2) * (x * x - 1) := by
  have h₁ : π * (1 - x) / 2 * sinc (π * (1 - x) / 2) = cos (π * x / 2) := by
    rw [mul_sinc, ← sin_pi_div_two_sub]; ring_nf
  have h₂ : π * (1 + x) / 2 * sinc (π * (1 + x) / 2) = cos (π * x / 2) := by
    rw [mul_sinc, ← sin_add_pi_div_two]; ring_nf
  linear_combination sin_sq_add_cos_sq (π * x / 2) +
    π * (1 + x) / 2 * sinc (π * (1 + x) / 2) * h₁ + cos (π * x / 2) * h₂

/-- The subtraction formula for `t ↦ t sinc (t a)`, which is `sin (t a) / a` for `a ≠ 0`:
`(t - s) sinc ((t - s) a) = t sinc (t a) cos (s a) - cos (t a) s sinc (s a)`. -/
theorem sub_mul_sinc_sub_mul (a s t : ℝ) :
    (t - s) * sinc ((t - s) * a) =
      t * sinc (t * a) * cos (s * a) - cos (t * a) * (s * sinc (s * a)) := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · rw [mul_comm (t - s) a, mul_comm t a, mul_comm s a, mul_sinc_mul_of_ne_zero h,
      mul_sinc_mul_of_ne_zero h, mul_sinc_mul_of_ne_zero h, mul_sub, sin_sub]
    ring

/-- The subtraction formula for `cos (t a)`, in terms of `t ↦ t sinc (t a)`:
`cos ((t - s) a) = cos (s a) cos (t a) + a² s sinc (s a) t sinc (t a)`. -/
theorem cos_sub_mul (a s t : ℝ) :
    cos ((t - s) * a) =
      cos (s * a) * cos (t * a) + s * sinc (s * a) * (t * sinc (t * a)) * a ^ 2 := by
  rw [sub_mul, cos_sub, ← mul_sinc (s * a), ← mul_sinc (t * a)]
  ring

/-- The function `sinc` is nonnegative on `[-π, π]`. -/
theorem sinc_nonneg {x : ℝ} (hx : |x| ≤ π) : 0 ≤ sinc x := by
  wlog hx₀ : 0 ≤ x generalizing x
  · rw [← sinc_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  rcases hx₀.eq_or_lt with rfl | hx₀
  · simp
  rw [sinc_of_ne_zero hx₀.ne']
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx₀.le (abs_le.1 hx).2) hx₀.le

/-- **Jordan's inequality** in terms of `sinc`: `2 / π ≤ sinc x` whenever `|x| ≤ π / 2`. -/
theorem two_div_pi_le_sinc {x : ℝ} (hx : |x| ≤ π / 2) : 2 / π ≤ sinc x := by
  wlog hx₀ : 0 ≤ x generalizing x
  · rw [← sinc_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  rcases hx₀.eq_or_lt with rfl | hx₀
  · rw [sinc_zero, div_le_one pi_pos]
    exact two_le_pi
  rw [sinc_of_ne_zero hx₀.ne', le_div_iff₀ hx₀]
  exact mul_le_sin hx₀.le ((le_abs_self x).trans hx)

/-- `|sinc x - 1| ≤ x² / 6` for every real `x`. -/
theorem abs_sinc_sub_one_le (x : ℝ) : |sinc x - 1| ≤ x ^ 2 / 6 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < |x| := abs_pos.2 hx
  rw [sinc_of_ne_zero hx, div_sub_one hx, abs_div, div_le_iff₀ hx', abs_sub_comm]
  calc |x - sin x| ≤ |x| ^ 3 / 6 := abs_sub_sin_le x
    _ = x ^ 2 / 6 * |x| := by rw [← sq_abs x]; ring

/-- `1 - cos x = (x² / 2) sinc (x / 2)²` for every real `x`. -/
theorem one_sub_cos_eq_sq_div_two_mul_sinc_sq (x : ℝ) :
    1 - cos x = x ^ 2 / 2 * sinc (x / 2) ^ 2 := by
  have h₁ := cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h₁
  have h₂ := sin_sq_add_cos_sq (x / 2)
  rw [← mul_sinc (x / 2)] at h₂
  linear_combination -h₁ - 2 * h₂

/-- At the half-integer points, `|sinc (π (1 / 2 + m))| = (2 / π) |2 m + 1|⁻¹`. -/
theorem abs_sinc_pi_mul_one_half_add_intCast (m : ℤ) :
    |sinc (π * (1 / 2 + m))| = 2 / π * |2 * (m : ℝ) + 1|⁻¹ := by
  have h2m : 2 * (m : ℝ) + 1 ≠ 0 := by
    have : 2 * m + 1 ≠ 0 := by omega
    exact_mod_cast this
  have hsin : sin (π / 2 * (2 * m + 1)) = (-1) ^ m := by
    rw [show π / 2 * (2 * m + 1) = π / 2 + m * π by ring, sin_add_int_mul_pi, sin_pi_div_two,
      mul_one]
  rw [show π * (1 / 2 + m) = π / 2 * (2 * m + 1) by ring,
    sinc_of_ne_zero (mul_ne_zero (by positivity) h2m), hsin]
  simp [abs_mul, abs_of_pos pi_pos, div_eq_mul_inv, mul_comm]

/-- At the half-integer points, `sinc (π (1 / 2 + m)) ^ 2 = (2 / π) ^ 2 / (2 m + 1) ^ 2`. -/
theorem sinc_pi_mul_one_half_add_intCast_sq (m : ℤ) :
    sinc (π * (1 / 2 + m)) ^ 2 = (2 / π) ^ 2 / (2 * (m : ℝ) + 1) ^ 2 := by
  rw [← sq_abs, abs_sinc_pi_mul_one_half_add_intCast, mul_pow, inv_pow, sq_abs, ← div_eq_mul_inv]

/-- `sinc` vanishes at the nonzero integer multiples of `π`. -/
theorem sinc_pi_mul_intCast {m : ℤ} (hm : m ≠ 0) : sinc (π * m) = 0 := by
  rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero (Int.cast_ne_zero.mpr hm)), mul_comm π,
    sin_int_mul_pi, zero_div]

/-- On `(0, π / 2]`, `1 / sin x ≤ 1 / x + π² / 24`: the gap `(1 - sinc x) / (x sinc x)` is at most
`(x² / 6) / (2 x / π) ≤ π² / 24`. -/
theorem inv_sin_le_inv_add {x : ℝ} (hx₀ : 0 < x) (hx : x ≤ π / 2) :
    (sin x)⁻¹ ≤ x⁻¹ + π ^ 2 / 24 := by
  have hsinc : 2 / π ≤ sinc x := two_div_pi_le_sinc (by rwa [abs_of_pos hx₀])
  have hsub : 1 - sinc x ≤ x ^ 2 / 6 :=
    (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (abs_sinc_sub_one_le x))
  have hsinc₀ : 0 < sinc x := lt_of_lt_of_le (by positivity) hsinc
  rw [← mul_sinc x, inv_le_iff_one_le_mul₀' (by positivity)]
  have h₁ : x ^ 2 / 6 ≤ π ^ 2 / 24 * x * (2 / π) := by
    have : π ^ 2 / 24 * x * (2 / π) = π * x / 12 := by field_simp; ring
    rw [this]
    nlinarith [pi_pos]
  have h₂ : π ^ 2 / 24 * x * (2 / π) ≤ π ^ 2 / 24 * x * sinc x :=
    mul_le_mul_of_nonneg_left hsinc (by positivity)
  have h₃ : x * sinc x * (x⁻¹ + π ^ 2 / 24) = sinc x + π ^ 2 / 24 * x * sinc x := by
    field_simp
  rw [h₃]
  linarith

end Real

namespace TauCeti

open Real

/-- On `[-1 / 2, 1 / 2]`, `sinc x` is at least `23 / 24`, since `|sinc x - 1| ≤ x² / 6`. -/
theorem le_sinc_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : 23 / 24 ≤ sinc x := by
  have hsq : x ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq.2 (hx.trans (le_abs_self _))
  linarith [(abs_le.1 (abs_sinc_sub_one_le x)).1]

end TauCeti
