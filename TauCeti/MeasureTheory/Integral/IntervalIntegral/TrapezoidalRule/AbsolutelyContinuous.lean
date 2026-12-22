/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule.Basic

/-!
# Quadrature errors for absolutely continuous functions

Mathlib bounds the error of the trapezoidal rule through a bound on the second derivative
(`trapezoidal_error_le`). For a function that is only absolutely continuous, the natural measure
of its oscillation is `∫_a^b ‖f'‖`, the integral of the norm of its almost-everywhere derivative,
and the errors of the elementary quadrature rules are bounded by the step times this quantity.

## Main results

* `AbsolutelyContinuousOnInterval.norm_integral_sub_smul_le`: the rectangle rule with an
  arbitrary node `c ∈ [a, b]`, `‖∫_a^b γ - (b - a) γ c‖ ≤ (b - a) ∫_a^b ‖γ'‖`, for a curve in a
  finite-dimensional real normed space.
* `AbsolutelyContinuousOnInterval.abs_trapezoidal_error_le`: the composite trapezoidal rule with
  `N ≥ 1` cells has error at most `((b - a) / N) ∫_a^b |f'|` for a real absolutely continuous `f`.
* `AbsolutelyContinuousOnInterval.abs_integral_sub_mul_sum_range_sub_le`: the same bound for the
  composite trapezoidal rule with step `h` and `K` cells, written through its values at the nodes.
-/

public section

open MeasureTheory Set intervalIntegral

namespace AbsolutelyContinuousOnInterval

section FiniteDimensional

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {γ : ℝ → F} {a b : ℝ}

/-- **The rectangle rule for an absolutely continuous curve.** Replacing an absolutely continuous
curve by its value at any point `c` of `[a, b]` changes its integral over `[a, b]` by at most
`(b - a) ∫_a^b ‖γ'‖`. -/
theorem norm_integral_sub_smul_le (hγ : AbsolutelyContinuousOnInterval γ a b) {c : ℝ}
    (hc : c ∈ Icc a b) :
    ‖(∫ t in a..b, γ t) - (b - a) • γ c‖ ≤ (b - a) * ∫ t in a..b, ‖deriv γ t‖ := by
  have hab : a ≤ b := hc.1.trans hc.2
  have h : (∫ t in a..b, γ t) - (b - a) • γ c = ∫ t in a..b, (γ t - γ c) := by
    rw [integral_sub hγ.continuousOn.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [h, ← abs_of_nonneg (sub_nonneg.2 hab), mul_comm]
  refine norm_integral_le_of_norm_le_const fun t ht ↦ ?_
  rw [uIoc_of_le hab] at ht
  exact hγ.norm_sub_le_integral_norm_deriv_of_mem hc (Ioc_subset_Icc_self ht)

end FiniteDimensional

variable {f : ℝ → ℝ} {a b : ℝ}

/-- **The trapezoidal rule for an absolutely continuous function.** With `N ≥ 1` cells, the error
of the composite trapezoidal rule between `a` and `b` is at most the step `(b - a) / N` times
`∫_a^b |f'|`; both factors change sign when `a` and `b` are exchanged. -/
theorem abs_trapezoidal_error_le (hf : AbsolutelyContinuousOnInterval f a b) {N : ℕ}
    (hN : 0 < N) :
    |trapezoidal_error f N a b| ≤ (b - a) / N * ∫ t in a..b, |deriv f t| := by
  wlog hab : a ≤ b generalizing a b
  · rw [trapezoidal_error_symm f hN, abs_neg, integral_symm]
    convert this hf.symm (le_of_not_ge hab) using 1
    ring
  set h := (b - a) / N
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.2 hab) N.cast_nonneg
  have hb : b = a + N * h := by
    have : (N : ℝ) * h = b - a := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')
    linarith
  have hp : ∀ i : ℕ, i ≤ N → a + i * h ∈ Icc a b := fun i hi ↦ by
    have : (i : ℝ) * h ≤ N * h := by gcongr
    constructor <;> nlinarith
  have hp' : ∀ i : ℕ, i < N → a + (i + 1) * h ∈ Icc a b := fun i hi ↦ by
    simpa using hp (i + 1) hi
  have hcell : ∀ i ∈ Finset.range N, |trapezoidal_error f 1 (a + i * h) (a + (i + 1) * h)| ≤
      h * ∫ t in a + i * h..a + (i + 1) * h, |deriv f t| := fun i hi ↦ by
    have hi := Finset.mem_range.1 hi
    have hfi := hf.mono (uIcc_subset_uIcc (Icc_subset_uIcc (hp i hi.le))
      (Icc_subset_uIcc (hp' i hi)))
    set l := a + i * h with hl
    set r := a + (i + 1) * h with hr
    have hrl : r - l = h := by rw [hl, hr]; ring
    have hle : l ≤ r := by linarith
    have h₁ := hfi.norm_integral_sub_smul_le (left_mem_Icc.2 hle)
    have h₂ := hfi.norm_integral_sub_smul_le (right_mem_Icc.2 hle)
    simp only [Real.norm_eq_abs, smul_eq_mul, hrl] at h₁ h₂
    -- On each cell, the trapezoid value is the average of the two rectangle values at the ends.
    rw [trapezoidal_error, trapezoidal_integral_one, abs_sub_comm, hrl,
      show (∫ t in l..r, f t) - h / 2 * (f l + f r) =
        ((∫ t in l..r, f t) - h * f l + ((∫ t in l..r, f t) - h * f r)) / 2 by ring,
      abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_add_le ((∫ t in l..r, f t) - h * f l) ((∫ t in l..r, f t) - h * f r)]
  have hVi : IntervalIntegrable (fun t ↦ |deriv f t|) volume a (a + N * h) :=
    hb ▸ hf.intervalIntegrable_deriv.abs
  have hfi : IntervalIntegrable f volume a (a + N * h) := hb ▸ hf.continuousOn.intervalIntegrable
  rw [hb, ← sum_trapezoidal_error_adjacent_intervals hN hfi]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  have := sum_integral_adjacent_intervals (a := fun i : ℕ ↦ a + i * h) (n := N)
    (f := fun t ↦ |deriv f t|) (μ := volume) fun i hi ↦ hVi.mono_set
      (uIcc_subset_uIcc (Icc_subset_uIcc (by simpa [← hb] using hp i hi.le))
        (Icc_subset_uIcc (by simpa [← hb] using hp (i + 1) hi)))
  simpa using this

/-- **The trapezoidal rule through its nodes.** For a function absolutely continuous between `p₀`
and `p₀ + K h`, the composite trapezoidal rule with step `h` and `K` cells, written as `h` times
the sum of the values at the nodes `p₀ + j h`, `0 ≤ j ≤ K`, minus half of the two end values,
differs from the integral by at most `h ∫ |f'|`. The case `K = 0` is included, and `h` may have
either sign. -/
theorem abs_integral_sub_mul_sum_range_sub_le {p₀ h : ℝ} {K : ℕ}
    (hf : AbsolutelyContinuousOnInterval f p₀ (p₀ + K * h)) :
    |(∫ t in p₀..p₀ + K * h, f t) -
        h * (∑ j ∈ Finset.range (K + 1), f (p₀ + j * h) - (f p₀ + f (p₀ + K * h)) / 2)| ≤
      h * ∫ t in p₀..p₀ + K * h, |deriv f t| := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have := hf.abs_trapezoidal_error_le hK
  rw [trapezoidal_error, TauCeti.trapezoidal_integral_eq_mul_sum_range_sub, abs_sub_comm] at this
  convert this using 2
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hK']

end AbsolutelyContinuousOnInterval
