/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Exp.Trunc
public import Mathlib.Analysis.SpecialFunctions.Exp

import TauCeti.Analysis.SpecialFunctions.Exp.Taylor

/-!
# Approximation of the exponential by its Taylor polynomial

At a nonpositive argument the exact Taylor integral remainder of the real exponential is
bounded by the magnitude of the first omitted power divided by the factorial of the polynomial
degree bound. This controls the decaying exponential uniformly on a unit time interval.
-/

public section

namespace Real

/-- For a nonpositive argument `z * t`, the Taylor polynomial of `exp (z X)` of degree at most
`n` evaluated at `t` approximates `exp (z * t)` with absolute error at most
`|z * t|^(n+1) / n!`. -/
theorem abs_exp_sub_eval_trunc_rescale_exp_le_of_nonpos (n : ℕ) {z t : ℝ} (h : z * t ≤ 0) :
    |exp (z * t) - (PowerSeries.trunc (n + 1) (PowerSeries.rescale z (PowerSeries.exp ℝ))).eval t| ≤
      |z * t| ^ (n + 1) / n.factorial := by
  have heval : (PowerSeries.trunc (n + 1) (PowerSeries.rescale z (PowerSeries.exp ℝ))).eval t =
      ∑ i ∈ Finset.range (n + 1), (z * t) ^ i / i.factorial := by
    rw [PowerSeries.eval_trunc_rescale_exp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [div_eq_mul_inv, one_mul, map_inv₀, map_natCast]
    ring
  rw [heval, exp_sub_sum_range_succ_eq_integral]
  simp only [abs_mul, abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ n.factorial)]
  have hnon : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) ^ n * exp (z * t * s) :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (pow_nonneg (sub_nonneg.2 hs.2) n) (exp_pos _).le
  rw [abs_of_nonneg hnon]
  refine mul_le_of_le_one_right (by positivity) ?_
  calc
    _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const fun s hs ↦
          (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 hs.2) n)
            (exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg h hs.1))).trans
              (pow_le_one₀ (sub_nonneg.2 hs.2) (by linarith [hs.1]))
    _ = 1 := by simp

end Real
