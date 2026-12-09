/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The exponential series in `ℝ≥0∞`

`ENNReal.tsum_pow_div_factorial_lt_top_iff` transfers `Real.summable_pow_div_factorial`
to finiteness of the exponential series at finite arguments in `ℝ≥0∞`.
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

end ENNReal
