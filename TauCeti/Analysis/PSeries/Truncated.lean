/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Asymptotics.Sum.Rpow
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
second rests on the bound `∑_{1 ≤ k ≤ n} k ^ (-r) ≤ n ^ (1 - r) / (1 - r)` for `0 ≤ r < 1` on
the partial sums of the divergent series `∑ k ^ (-r)` (`TauCeti.sum_range_add_one_rpow_le`).

## Main results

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

/-- Splitting `(y / k) ^ r` into `y ^ r * k ^ (-r)`, for `y ≥ 0`. -/
private theorem div_natCast_rpow_eq {r y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    (y / k) ^ r = y ^ r * (k : ℝ) ^ (-r) := by
  rw [Real.div_rpow hy (Nat.cast_nonneg k), Real.rpow_neg (Nat.cast_nonneg k), div_eq_mul_inv]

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
  have hterm (k : ℕ) : (y / k) ^ r = y ^ r * (k : ℝ) ^ (-r) := div_natCast_rpow_eq hy.le k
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
      congr 1
      exact tsum_congr fun i ↦ by push_cast; ring_nf
    _ ≤ (y / m) ^ r + y ^ r * ((m : ℝ) ^ (1 - r) / (r - 1)) := by gcongr
    _ = (y / m) ^ r + y * (y / m) ^ (r - 1) / (r - 1) := by
      have key : y ^ r * (m : ℝ) ^ (1 - r) = y * (y / m) ^ (r - 1) := by
        simp only [Real.div_rpow hy.le hm0.le, Real.rpow_sub hy, Real.rpow_sub hm0, Real.rpow_one]
        field_simp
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
      rw [sum_range_succ']
      simp only [Nat.cast_zero, div_zero, Real.zero_rpow hr0.ne', add_zero, mul_sum,
        div_natCast_rpow_eq hy]
    _ ≤ y ^ r * ((m : ℝ) ^ (1 - r) / (1 - r)) := by
      gcongr
      simpa only [Nat.cast_add, Nat.cast_one, show -r + 1 = 1 - r by ring] using
        sum_range_add_one_rpow_le (neg_lt_neg hr1) (neg_nonpos.mpr hr0.le) m
    _ ≤ y ^ r * (y ^ (1 - r) / (1 - r)) := by gcongr
    _ = y / (1 - r) := by
      rw [← mul_div_assoc, ← Real.rpow_add' hy (by norm_num)]
      simp

end TauCeti
