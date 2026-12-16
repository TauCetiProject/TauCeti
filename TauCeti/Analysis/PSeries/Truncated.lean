/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.Analysis.PSeries.Tail

/-!
# Truncated `p`-series weighted by the cut-off

For a level `y ≥ 0`, the sums of `(y / k) ^ r` over the natural numbers `k ≥ y` and over those
`k < y` are bounded by a constant multiple of `y`:

* for `r > 1`, `∑_{k ≥ y} (y / k) ^ r ≤ r / (r - 1) * y`;
* for `0 < r < 1`, `∑_{k < y} (y / k) ^ r ≤ y / (1 - r)`.

These are the deterministic estimates behind truncation arguments for strong laws of large
numbers: when `y = |x| ^ p` is the `p`-th power of an observation `x` truncated at the levels
`k ^ (1 / p)`, they bound the total contribution of the truncated moments by `E |x| ^ p`. The
second rests on the comparison of a partial sum of the divergent series `∑ k ^ (-r)` with the
integral of `x ^ (-r)`, `∑_{1 ≤ k ≤ n} k ^ (-r) ≤ n ^ (1 - r) / (1 - r)` for `0 ≤ r < 1`.

## Main results

* `TauCeti.sum_range_natCast_add_one_rpow_neg_le`:
  `∑_{i < n} (i + 1) ^ (-r) ≤ n ^ (1 - r) / (1 - r)` for `0 ≤ r < 1`.
* `TauCeti.sum_range_filter_le_div_rpow_le`: `∑_{k < n, y ≤ k} (y / k) ^ r ≤ r / (r - 1) * y`
  for `1 < r`.
* `TauCeti.sum_range_filter_lt_div_rpow_le`: `∑_{k < n, k < y} (y / k) ^ r ≤ y / (1 - r)` for
  `0 < r < 1`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, proof of Theorem 2.5.12.
-/

public section

open Finset

namespace TauCeti

/-- **Partial sums of a divergent `p`-series.** For `0 ≤ r < 1`,
`∑_{1 ≤ k ≤ n} k ^ (-r) ≤ n ^ (1 - r) / (1 - r)`, the integral of `x ^ (-r)` over `(0, n)`. -/
theorem sum_range_natCast_add_one_rpow_neg_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ range n, ((i + 1 : ℕ) : ℝ) ^ (-r) ≤ (n : ℝ) ^ (1 - r) / (1 - r) := by
  have h := AntitoneOn.sum_le_integral_of_integrableOn (x₀ := 0) (a := n)
    (f := fun x : ℝ ↦ x ^ (-r))
    ((Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.2 hr0)).mono fun _ hx ↦ hx.1)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
  rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
    zero_add] at h
  simpa only [zero_add, show -r + 1 = 1 - r by ring] using h

/-- **The tail of a `p`-series weighted by the cut-off.** For `r > 1` and `y ≥ 0`, the sum of
`(y / k) ^ r` over the natural numbers `k ≥ y` (below any bound `n`) is at most
`r / (r - 1) * y`. -/
theorem sum_range_filter_le_div_rpow_le {r y : ℝ} (hr : 1 < r) (hy : 0 ≤ y) (n : ℕ) :
    ∑ k ∈ range n with y ≤ (k : ℕ), (y / k) ^ r ≤ r / (r - 1) * y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [Real.zero_rpow (by linarith : r ≠ 0)]
  -- Every index is at least `m = ⌈y⌉₊ ≥ 1`.
  set m := ⌈y⌉₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hy).ne'
  have hm0 : (0 : ℝ) < m := one_pos.trans_le hm1
  have hym : y ≤ m := Nat.le_ceil y
  have hterm (k : ℕ) : (y / k) ^ r = y ^ r * (k : ℝ) ^ (-r) := by
    rw [Real.div_rpow hy.le (Nat.cast_nonneg k), Real.rpow_neg (Nat.cast_nonneg k), div_eq_mul_inv]
  have hsum : Summable fun i : ℕ ↦ (y / ((m + i : ℕ) : ℝ)) ^ r := by
    simp_rw [hterm, add_comm m]
    exact ((summable_nat_add_iff m).2 (Real.summable_nat_rpow.2 (by linarith))).mul_left _
  have hsub : {k ∈ range n | y ≤ (k : ℕ)} ⊆ Ico m n := fun k hk ↦ by
    rw [mem_filter, mem_range] at hk
    exact mem_Ico.2 ⟨Nat.ceil_le.2 hk.2, hk.1⟩
  have htail := tsum_natCast_add_rpow_neg_le hr.le (Nat.ceil_pos.2 hy)
  calc ∑ k ∈ range n with y ≤ (k : ℕ), (y / k) ^ r
      ≤ ∑ k ∈ Ico m n, (y / k) ^ r :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ i ∈ range (n - m), (y / ((m + i : ℕ) : ℝ)) ^ r := sum_Ico_eq_sum_range _ m n
    _ ≤ ∑' i, (y / ((m + i : ℕ) : ℝ)) ^ r := hsum.sum_le_tsum _ fun _ _ ↦ by positivity
    _ = (y / m) ^ r + y ^ r * ∑' i : ℕ, ((i + m + 1 : ℕ) : ℝ) ^ (-r) := by
      rw [hsum.tsum_eq_zero_add, ← tsum_mul_left]
      simp only [add_zero, hterm]
      congr 2 with i
      congr 3
      omega
    _ ≤ (y / m) ^ r + y ^ r * ((m : ℝ) ^ (1 - r) / (r - 1)) := by gcongr
    _ = (y / m) ^ r + y * (y / m) ^ (r - 1) / (r - 1) := by
      have key : y ^ r * (m : ℝ) ^ (1 - r) = y * (y / m) ^ (r - 1) := by
        rw [Real.div_rpow hy.le hm0.le, mul_div_assoc', ← Real.rpow_one_add' hy.le (by linarith),
          add_sub_cancel, show 1 - r = -(r - 1) by ring, Real.rpow_neg hm0.le, div_eq_mul_inv]
      rw [mul_div_assoc', key]
    _ ≤ y + y * 1 / (r - 1) := by
      have hym' : y / m ≤ 1 := div_le_one_of_le₀ hym hm0.le
      gcongr
      · exact (Real.rpow_le_self_of_le_one (by positivity) hym' hr.le).trans
          (div_le_self hy.le hm1)
      · exact Real.rpow_le_one (by positivity) hym' (by linarith)
    _ = r / (r - 1) * y := by
      field_simp
      ring

/-- **The head of a `p`-series weighted by the cut-off.** For `0 < r < 1` and `y ≥ 0`, the sum
of `(y / k) ^ r` over the natural numbers `k < y` (below any bound `n`) is at most
`y / (1 - r)`. The term `k = 0` vanishes since `0⁻¹ = 0` in the reals. -/
theorem sum_range_filter_lt_div_rpow_le {r y : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hy : 0 ≤ y)
    (n : ℕ) : ∑ k ∈ range n with (k : ℕ) < y, (y / k) ^ r ≤ y / (1 - r) := by
  set m := ⌊y⌋₊
  have hmy : (m : ℝ) ≤ y := Nat.floor_le hy
  have hsub : {k ∈ range n | (k : ℕ) < y} ⊆ range (m + 1) := fun k hk ↦ by
    rw [mem_filter] at hk
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hk.2.le))
  calc ∑ k ∈ range n with (k : ℕ) < y, (y / k) ^ r
      ≤ ∑ k ∈ range (m + 1), (y / k) ^ r :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = y ^ r * ∑ i ∈ range m, ((i + 1 : ℕ) : ℝ) ^ (-r) := by
      rw [sum_range_succ', Nat.cast_zero, div_zero, Real.zero_rpow hr0.ne', add_zero, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Real.div_rpow hy (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _),
        div_eq_mul_inv]
    _ ≤ y ^ r * ((m : ℝ) ^ (1 - r) / (1 - r)) := by
      gcongr
      exact sum_range_natCast_add_one_rpow_neg_le hr0.le hr1 m
    _ ≤ y ^ r * (y ^ (1 - r) / (1 - r)) := by gcongr
    _ = y / (1 - r) := by
      rw [← mul_div_assoc, ← Real.rpow_add' hy (by norm_num), add_sub_cancel, Real.rpow_one]

end TauCeti
