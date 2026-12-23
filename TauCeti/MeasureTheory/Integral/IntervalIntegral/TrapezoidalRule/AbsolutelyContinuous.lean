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
and the error of the trapezoidal rule is bounded by the step times this quantity. On each cell the
trapezoid value is the average of two rectangle values, so the bound follows from the rectangle
rule `AbsolutelyContinuousOnInterval.norm_integral_sub_smul_le`.

## Main results

* `AbsolutelyContinuousOnInterval.abs_trapezoidal_error_le`: the composite trapezoidal rule with
  `N ≥ 1` cells has error at most `((b - a) / N) ∫_a^b |f'|` for a real absolutely continuous `f`.
* `AbsolutelyContinuousOnInterval.abs_integral_sub_mul_sum_range_sub_le`: the same bound for the
  composite trapezoidal rule with step `h` and `K` cells, written through its values at the nodes.
-/

public section

open MeasureTheory Set intervalIntegral

namespace AbsolutelyContinuousOnInterval

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The trapezoidal rule with one cell: since the trapezoid value is the average of the two
rectangle values at the ends, its error is at most `(r - l) ∫_l^r |f'|`. -/
private theorem abs_trapezoidal_error_one_le {l r : ℝ} (hf : AbsolutelyContinuousOnInterval f l r)
    (hlr : l ≤ r) : |trapezoidal_error f 1 l r| ≤ (r - l) * ∫ t in l..r, |deriv f t| := by
  have h₁ := hf.norm_integral_sub_smul_le (left_mem_Icc.2 hlr)
  have h₂ := hf.norm_integral_sub_smul_le (right_mem_Icc.2 hlr)
  simp only [Real.norm_eq_abs, smul_eq_mul] at h₁ h₂
  rw [trapezoidal_error, trapezoidal_integral_one, abs_sub_comm,
    show (∫ t in l..r, f t) - (r - l) / 2 * (f l + f r) =
      ((∫ t in l..r, f t) - (r - l) * f l + ((∫ t in l..r, f t) - (r - l) * f r)) / 2 by ring,
    abs_div, abs_two, div_le_iff₀ two_pos]
  linarith [abs_add_le ((∫ t in l..r, f t) - (r - l) * f l) ((∫ t in l..r, f t) - (r - l) * f r)]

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
    have hrl : a + (i + 1) * h - (a + i * h) = h := by ring
    have := abs_trapezoidal_error_one_le
      (hf.mono (uIcc_subset_uIcc (Icc_subset_uIcc (hp i hi.le)) (Icc_subset_uIcc (hp' i hi))))
      (by linarith)
    rwa [hrl] at this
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
