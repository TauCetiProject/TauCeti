/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sum of integers up to a real bound

Using `Finset.sum_range_id_mul_two`, we prove the explicit remainder bound
`TauCeti.sum_natCast_Icc_abs_sub_half_sq_le_half_rpow` for the sum up to `⌊x⌋₊`.
-/

open Finset
open scoped BigOperators

public section

namespace TauCeti

/-- For `0 ≤ x` and `1 ≤ c ≤ 2`, the sum of the positive integers up to `x`
differs from `x ^ 2 / 2` by at most `x ^ c / 2` (Ramaré, *An explicit density estimate for
Dirichlet L-series*, Lemma 4.3). -/
theorem sum_natCast_Icc_abs_sub_half_sq_le_half_rpow {x c : ℝ} (hx : 0 ≤ x)
    (hc : c ∈ Set.Icc (1 : ℝ) 2) :
    |(∑ q ∈ Icc 1 ⌊x⌋₊, (q : ℝ)) - x ^ 2 / 2| ≤ x ^ c / 2 := by
  obtain hx1 | hx1 := lt_or_ge x 1
  · have hempty : Icc 1 ⌊x⌋₊ = ∅ :=
      Icc_eq_empty (not_le_of_gt ((Nat.floor_lt_one hx).2 hx1))
    rw [hempty, sum_empty, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    gcongr
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_ge' hx hx1.le (zero_le_one.trans hc.1) hc.2
  · set n := ⌊x⌋₊
    have hnx : (n : ℝ) ≤ x := Nat.floor_le hx
    have hxn : x ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hsum : (∑ q ∈ Icc 1 n, (q : ℝ)) * 2 = (n : ℝ) * (n + 1) := by
      have hinterval : insert 0 (Icc 1 n) = range (n + 1) :=
        (insert_Icc_succ_left_eq_Icc (Nat.zero_le n)).trans (Nat.range_succ_eq_Icc_zero n).symm
      have hnot : 0 ∉ Icc 1 n := fun h => Nat.not_succ_le_zero 0 (mem_Icc.mp h).1
      have hsumNat : (∑ q ∈ Icc 1 n, q) * 2 = n * (n + 1) := by
        simpa only [← hinterval, sum_insert hnot, zero_add, Nat.add_sub_cancel, mul_comm (n + 1) n]
          using sum_range_id_mul_two (n + 1)
      rw [← Nat.cast_sum]
      exact_mod_cast hsumNat
    have hpow : x ≤ x ^ c := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hc.1
    have hlower : 0 ≤ ((n : ℝ) + 1 - x) * ((n : ℝ) + x) :=
      mul_nonneg (sub_nonneg.mpr hxn) (by positivity)
    have hupper : 0 ≤ (x - (n : ℝ)) * (x + (n : ℝ) + 1) :=
      mul_nonneg (sub_nonneg.mpr hnx) (by positivity)
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith only [hsum, hpow, hlower, hupper]

end TauCeti
