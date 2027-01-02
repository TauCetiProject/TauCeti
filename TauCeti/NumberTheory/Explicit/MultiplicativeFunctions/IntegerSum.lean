/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.NumberTheory.AbelSummation.Basic

/-!
# Sum of integers up to a real bound

`TauCeti.abs_sum_Icc_one_natFloor_sub_sq_div_two_le_rpow_div_two` shows that for
`0 ≤ x` and `1 ≤ c ≤ 2`, the sum of the positive integers up to `x` differs
from `x ^ 2 / 2` by at most `x ^ c / 2`. This is the base estimate for explicit
averages of multiplicative functions in Ramaré, *An explicit density estimate
for Dirichlet L-series*, Lemma 4.3.
-/

open Finset
open scoped BigOperators

public section

namespace TauCeti

/-- For `0 ≤ x` and `1 ≤ c ≤ 2`, the sum of the positive integers up to `x`
differs from `x ^ 2 / 2` by at most `x ^ c / 2` (Ramaré, *An explicit density estimate for
Dirichlet L-series*, Lemma 4.3). -/
theorem abs_sum_Icc_one_natFloor_sub_sq_div_two_le_rpow_div_two {x c : ℝ} (hx : 0 ≤ x)
    (hc : c ∈ Set.Icc (1 : ℝ) 2) :
    |(∑ q ∈ Icc 1 ⌊x⌋₊, (q : ℝ)) - x ^ 2 / 2| ≤ x ^ c / 2 := by
  obtain hx1 | hx1 := lt_or_ge x 1
  · rw [sum_Icc_one_natFloor_eq_zero _ hx1, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    gcongr
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_ge' hx hx1.le (zero_le_one.trans hc.1) hc.2
  · set n := ⌊x⌋₊
    have hnx : (n : ℝ) ≤ x := Nat.floor_le hx
    have hxn : x ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hsum : (∑ q ∈ Icc 1 n, (q : ℝ)) * 2 = (n : ℝ) * (n + 1) := by
      rw [← sum_Icc_zero_eq_sum_Icc_one (by simp), ← Nat.range_succ_eq_Icc_zero,
        sum_range_natCast_mul_two]
      push_cast
      ring
    have hpow : x ≤ x ^ c := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hc.1
    have hlower : 0 ≤ ((n : ℝ) + 1 - x) * ((n : ℝ) + x) :=
      mul_nonneg (sub_nonneg.mpr hxn) (by positivity)
    have hupper : 0 ≤ (x - (n : ℝ)) * (x + (n : ℝ) + 1) :=
      mul_nonneg (sub_nonneg.mpr hnx) (by positivity)
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith only [hsum, hpow, hlower, hupper]

end TauCeti
