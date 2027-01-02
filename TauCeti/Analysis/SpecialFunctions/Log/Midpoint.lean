/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithm of a midpoint

For `c > 0` the function `t ↦ log ((t⁺ + c) / 2)` is continuous and monotone on all of `ℝ`, whereas
`log` itself is neither at `0`. Replacing a nonnegative quantity `t` by its midpoint with a positive
reference value `c` therefore gives a logarithm that behaves well where `t` vanishes.

The inequality between geometric and arithmetic mean, `√(a b) ≤ (a + b) / 2`, compares products: if
every `a i` is nonnegative, every `b i` is positive and `∏ b i ≤ exp R * ∏ a i`, then
`∑ log (b i) ≤ ∑ log ((a i + b i) / 2) + R / 2`.

## Main results

* `Real.continuous_log_midpoint`, `Real.monotone_log_midpoint`: for `c > 0`, the function
  `t ↦ log ((max t 0 + c) / 2)` is continuous and monotone.
* `Real.log_midpoint_sub_log_eq`: for `0 ≤ a` and `0 < b`, the difference
  `log ((a + b) / 2) - log b` is the value of that function with `c = 1` at the ratio `a / b`.
* `Real.sum_log_le_sum_log_midpoint`: for nonnegative `a i` and positive `b i`, a bound of `∏ b i`
  by a multiple of `∏ a i` gives a bound of `∑ log (b i)` by the sum of the logarithms of the
  midpoints.
-/

public section

namespace Real

/-- For `c > 0`, the function `t ↦ log ((t⁺ + c) / 2)` is continuous. -/
theorem continuous_log_midpoint {c : ℝ} (hc : 0 < c) :
    Continuous fun t : ℝ ↦ log ((max t 0 + c) / 2) :=
  Continuous.log (by fun_prop) fun t ↦ by positivity

/-- For `c > 0`, the function `t ↦ log ((t⁺ + c) / 2)` is monotone. -/
theorem monotone_log_midpoint {c : ℝ} (hc : 0 < c) :
    Monotone fun t : ℝ ↦ log ((max t 0 + c) / 2) :=
  fun _ _ h ↦ log_le_log (by positivity) (by gcongr)

/-- For `0 ≤ a` and `0 < b`, the log-ratio of the midpoint `(a + b) / 2` to `b` is the function
`t ↦ log ((t⁺ + 1) / 2)` at the ratio `a / b`. -/
theorem log_midpoint_sub_log_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    log ((a + b) / 2) - log b = log ((max (a / b) 0 + 1) / 2) := by
  rw [← log_div (by positivity) hb.ne', max_eq_left (by positivity)]
  congr 1
  field_simp

/-- If `∏ b i ≤ exp R * ∏ a i` for nonnegative `a i` and positive `b i`, then the sum of the
`log (b i)` is at most the sum of the logarithms of the midpoints `(a i + b i) / 2`, with half the
error `R`. This is the inequality `√(a b) ≤ (a + b) / 2` between geometric and arithmetic mean. -/
theorem sum_log_le_sum_log_midpoint {ι : Type*} {s : Finset ι} {a b : ι → ℝ} {R : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i)
    (h : ∏ i ∈ s, b i ≤ exp R * ∏ i ∈ s, a i) :
    ∑ i ∈ s, log (b i) ≤ ∑ i ∈ s, log ((a i + b i) / 2) + 2⁻¹ * R := by
  have hP : 0 < ∏ i ∈ s, b i := Finset.prod_pos hb
  have hQ : 0 < ∏ i ∈ s, a i := pos_of_mul_pos_right (hP.trans_le h) (exp_pos _).le
  have ha' (i : ι) (hi : i ∈ s) : 0 < a i := (ha i hi).lt_of_ne' fun h ↦
    hQ.ne' (Finset.prod_eq_zero hi h)
  have hl := log_le_log hP h
  rw [log_mul (exp_pos _).ne' hQ.ne', log_exp, log_prod fun i hi ↦ (hb i hi).ne',
    log_prod fun i hi ↦ (ha' i hi).ne'] at hl
  have hm (i : ι) (hi : i ∈ s) : 2⁻¹ * (log (a i) + log (b i)) ≤ log ((a i + b i) / 2) := by
    have := log_le_log (mul_pos (ha' i hi) (hb i hi))
      (show a i * b i ≤ ((a i + b i) / 2) ^ 2 by linarith [four_mul_le_sq_add (a i) (b i)])
    rw [log_mul (ha' i hi).ne' (hb i hi).ne', log_pow] at this
    push_cast at this
    linarith
  have hs := Finset.sum_le_sum hm
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

end Real
