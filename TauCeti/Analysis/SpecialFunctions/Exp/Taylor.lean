/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Exact Taylor integral remainder for the exponential function

For any order `n : ℕ` and any complex or real argument, the difference between `exp` and its
degree-`n` Taylor partial sum `∑ k ∈ range (n + 1), z ^ k / k!` equals the scaled integral
`z ^ (n + 1) / n! * ∫ s in 0..1, (1 - s) ^ n * exp (z * s)`. This specializes Mathlib's
`taylor_integral_remainder` to `s ↦ exp (z * s)` on `[0, 1]`.

## Main results

* `Complex.exp_sub_sum_range_succ_eq_integral`: exact integral remainder for `Complex.exp`.
* `Complex.norm_exp_sub_sum_le_of_re_nonpos`: on the closed left half-plane the remainder after
  `n` terms is at most `‖z‖ ^ n / n!`, for every `z` and not only for `‖z‖ ≤ 1`.
* `Real.exp_sub_sum_range_succ_eq_integral`: exact integral remainder for `Real.exp`.
* `Real.sum_le_exp_of_even`: since the remainder after a partial sum with an even number of terms
  carries an even power of `x`, such partial sums lie below `exp x` for every real `x`.
* `Real.one_add_add_sq_div_two_mul_le_exp_of_neg_le`: if `-c ≤ x`, then
  `1 + x + x ^ 2 / 2 * (1 - c / 3) ≤ exp x`, the lower companion of Bernstein's bound
  `Real.exp_le_one_add_add_sq_div_of_le`.
-/

public section

noncomputable section

open Set
open scoped Nat

namespace Complex

private theorem iteratedDerivWithin_Icc_cexp_mul_ofReal (z : ℂ) (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun t : ℝ => cexp (z * t)) (Icc 0 1) s = z ^ k * cexp (z * s) := by
  have hc : ContDiffAt ℝ k (fun t : ℝ => cexp (z * t)) s :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hc hs,
    TauCeti.iteratedDeriv_cexp_const_mul_ofReal]

/-- Exact integral remainder for the partial sums of `Complex.exp` at any order `n` and `z ∈ ℂ`:
`e^z - ∑_{k ≤ n} z^k / k! = z^{n + 1} / n! * ∫₀¹ (1 - s)^n e^{z s} ds`. -/
theorem exp_sub_sum_range_succ_eq_integral (n : ℕ) (z : ℂ) :
    exp z - ∑ k ∈ Finset.range (n + 1), z ^ k / (k ! : ℂ) =
      z ^ (n + 1) / (n ! : ℂ) * ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) ^ n * exp (z * s) := by
  let f : ℝ → ℂ := fun s => cexp (z * s)
  have hf : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc 0 1) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.contDiffOn
  have hrem := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := 1) (n := n) hf
  rw [Set.uIcc_of_le zero_le_one] at hrem
  have hf1 : f 1 = exp z := by simp [f]
  have hpoly : taylorWithinEval f n (Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), z ^ k / (k ! : ℂ) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd0 : iteratedDerivWithin k f (Icc 0 1) 0 = z ^ k := by
      simpa using iteratedDerivWithin_Icc_cexp_mul_ofReal z k
        (left_mem_Icc.mpr zero_le_one)
    rw [hd0, sub_zero, one_pow, mul_one, Complex.real_smul]
    push_cast
    rw [inv_mul_eq_div]
  have hint : (∫ s in (0 : ℝ)..1,
        ((1 - s) ^ n / (n ! : ℝ)) • iteratedDerivWithin (n + 1) f (Icc 0 1) s) =
      z ^ (n + 1) / (n ! : ℂ) * ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) ^ n * exp (z * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [iteratedDerivWithin_Icc_cexp_mul_ofReal z (n + 1) hs, Complex.real_smul]
    push_cast
    ring
  rw [hf1, hpoly, hint] at hrem
  exact hrem

/-- On the closed left half-plane the exponential series is approximated by its partial sums with
the remainder bound of the alternating real series: `‖e^z - ∑_{k < n} z^k / k!‖ ≤ ‖z‖^n / n!`
whenever `z.re ≤ 0`, with no restriction on `‖z‖`. -/
theorem norm_exp_sub_sum_le_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) (n : ℕ) :
    ‖exp z - ∑ k ∈ Finset.range n, z ^ k / (k ! : ℂ)‖ ≤ ‖z‖ ^ n / (n ! : ℝ) := by
  cases n with
  | zero => simpa [Complex.norm_exp] using hz
  | succ n =>
    rw [exp_sub_sum_range_succ_eq_integral, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    -- `‖e^{z s}‖ ≤ 1` on `[0, 1]`, and `∫₀¹ (1 - s)^n ds = 1 / (n + 1)`
    have hint : ‖∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) ^ n * exp (z * s)‖ ≤ 1 / (n + 1) := by
      calc ‖∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) ^ n * exp (z * s)‖
          ≤ ∫ s in (0 : ℝ)..1, (1 - s) ^ n := by
            refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
              (MeasureTheory.ae_of_all _ fun s hs ↦ ?_)
              (Continuous.intervalIntegrable (by fun_prop) _ _)
            rw [norm_mul, norm_pow, Complex.norm_exp, Complex.re_mul_ofReal,
              ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [hs.2])]
            exact mul_le_of_le_one_right (pow_nonneg (by linarith [hs.2]) _)
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz hs.1.le))
        _ = 1 / (n + 1) := by
          rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ n) 1]
          simp [integral_pow]
    calc ‖z‖ ^ (n + 1) / (n ! : ℝ) * ‖∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) ^ n * exp (z * s)‖
        ≤ ‖z‖ ^ (n + 1) / (n ! : ℝ) * (1 / (n + 1)) := by gcongr
      _ = ‖z‖ ^ (n + 1) / ((n + 1)! : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp

end Complex

namespace Real

/-- Exact integral remainder for the partial sums of `Real.exp` at any order `n` and `x ∈ ℝ`:
`e^x - ∑_{k ≤ n} x^k / k! = x^{n + 1} / n! * ∫₀¹ (1 - s)^n e^{x s} ds`. -/
theorem exp_sub_sum_range_succ_eq_integral (n : ℕ) (x : ℝ) :
    Real.exp x - ∑ k ∈ Finset.range (n + 1), x ^ k / (k ! : ℝ) =
      x ^ (n + 1) / (n ! : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s) ^ n * Real.exp (x * s) := by
  apply Complex.ofReal_inj.mp
  push_cast [Complex.ofReal_exp]
  rw [Complex.exp_sub_sum_range_succ_eq_integral, ← intervalIntegral.integral_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  push_cast [Complex.ofReal_exp]
  rfl

/-- A partial sum of the exponential series with an even number of terms lies below `exp x` for
every real `x`; for `0 ≤ x` every partial sum does (`Real.sum_le_exp_of_nonneg`). -/
theorem sum_le_exp_of_even {n : ℕ} (hn : Even n) (x : ℝ) :
    ∑ i ∈ Finset.range n, x ^ i / i ! ≤ exp x := by
  cases n with
  | zero => simpa using (exp_pos x).le
  | succ n =>
    have h := exp_sub_sum_range_succ_eq_integral n x
    have hint : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) ^ n * exp (x * s) :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        mul_nonneg (pow_nonneg (by linarith [hs.2]) _) (exp_pos _).le
    have := mul_nonneg (div_nonneg (hn.pow_nonneg x) (Nat.cast_nonneg n !)) hint
    linarith

/-- If `-c ≤ x`, then `1 + x + x ^ 2 / 2 * (1 - c / 3) ≤ exp x`. Only a lower bound on `x` is
needed. This is the lower companion of `Real.exp_le_one_add_add_sq_div_of_le`, and gives lower
bounds for moment-generating functions of variables bounded below. -/
theorem one_add_add_sq_div_two_mul_le_exp_of_neg_le {x c : ℝ} (hxc : -c ≤ x) :
    1 + x + x ^ 2 / 2 * (1 - c / 3) ≤ exp x := by
  have h := sum_le_exp_of_even (n := 4) (by decide) x
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg (sq_nonneg x) (neg_le_iff_add_nonneg.1 hxc)]

end Real

end
