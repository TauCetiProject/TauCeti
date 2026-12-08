/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The exponential series in `ℝ≥0∞`

`ENNReal.tsum_pow_div_factorial_lt_top_iff` transfers `Real.summable_pow_div_factorial`
to finiteness of the exponential series at finite arguments in `ℝ≥0∞`.
`ENNReal.tsum_ofReal_pow_div_factorial` evaluates the series: `∑ₙ x ^ n / n! = exp x` for real
`x ≥ 0`. `ENNReal.one_add_pow_eq_tsum_descFactorial` is the binomial expansion in falling
factorials, `(1 + s) ^ n = ∑ⱼ n^{(j)} s ^ j / j!`, the form in which the factorial moments of a
count give its probability generating function.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- The exponential series `∑ₙ b ^ n / n!` in `ℝ≥0∞` is finite exactly when `b` is finite. -/
theorem tsum_pow_div_factorial_lt_top_iff {b : ℝ≥0∞} :
    (∑' n : ℕ, b ^ n / n.factorial) < ∞ ↔ b < ∞ := by
  constructor
  · intro h
    have h₁ : b ≤ ∑' n : ℕ, b ^ n / n.factorial := by
      simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
        le_tsum (fun n : ℕ => b ^ n / n.factorial) 1
    exact h₁.trans_lt h
  · intro hb
    have h : (∑' n : ℕ, ((b.toNNReal ^ n / n.factorial : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := by
      apply tsum_coe_ne_top_iff_summable_coe.mpr
      simpa only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast] using
        Real.summable_pow_div_factorial (b.toNNReal : ℝ)
    refine lt_top_iff_ne_top.mpr ?_
    simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_toNNReal hb.ne] using h

/-- The exponential series in `ℝ≥0∞`: `∑ₙ x ^ n / n! = exp x` for a real `x ≥ 0`. -/
theorem tsum_ofReal_pow_div_factorial {x : ℝ} (hx : 0 ≤ x) :
    ∑' n : ℕ, ENNReal.ofReal x ^ n / n.factorial = ENNReal.ofReal (Real.exp x) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at hs
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs.summable]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hx, ENNReal.ofReal_natCast]

/-- The binomial expansion in falling factorials, as a series in `ℝ≥0∞`:
`(1 + s) ^ n = ∑ⱼ n^{(j)} s ^ j / j!`, where `n^{(j)} = n (n - 1) ⋯ (n - j + 1)` vanishes for
`j > n`. -/
theorem one_add_pow_eq_tsum_descFactorial (s : ℝ≥0∞) (n : ℕ) :
    (1 + s) ^ n = ∑' j : ℕ, (n.descFactorial j : ℝ≥0∞) * (s ^ j / j.factorial) := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj ↦ by
    rw [Nat.descFactorial_of_lt (by simpa using hj), Nat.cast_zero, zero_mul], add_comm, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    mul_right_comm, ENNReal.mul_div_cancel (by positivity) (by finiteness), mul_comm]

end ENNReal
