/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Two-sided geometric sums in ordered rings

For a ratio `a ≥ -1` and times `r` and `t`, the two-sided geometric sums satisfy
`(1 - a) Σ_{s < t} a ^ |r - s| ≤ 2`. For `a > 1` the left side is negative. For `r < t` the sum
splits at `s = r` into two one-sided geometric sums, and for `t ≤ r` it is
`a ^ (r + 1 - t) Σ_{k < t} a ^ k`. This bounds the sums of the correlations of a reversible
Markov chain along an eigenvector of its transition matrix.
-/

public section

namespace TauCeti

/-- The two-sided geometric sums `Σ_{s < t} a ^ |r - s|` of a ratio `a ≥ -1` satisfy
`(1 - a) Σ_{s < t} a ^ |r - s| ≤ 2` for all `r` and `t`. -/
theorem one_sub_mul_sum_pow_dist_le_two {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : R} (h₁ : -1 ≤ a) (r t : ℕ) :
    (1 - a) * ∑ s ∈ Finset.range t, a ^ Nat.dist r s ≤ 2 := by
  rcases lt_or_ge 1 a with h₂ | h₂
  · -- For `a > 1` the factor `1 - a` is negative and every term of the sum is positive.
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun _ _ => pow_nonneg (by linarith) _)).trans zero_le_two
  -- Every power of `a` lies in `[-1, 1]`.
  have hpow (k : ℕ) : -1 ≤ a ^ k ∧ a ^ k ≤ 1 :=
    abs_le.1 ((abs_pow a k).trans_le (pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨h₁, h₂⟩)))
  rcases le_or_gt t r with hr | hr
  · -- For `t ≤ r` the sum is `a ^ (r + 1 - t) Σ_{k < t} a ^ k`.
    have hC : ∑ s ∈ Finset.range t, a ^ Nat.dist r s =
        a ^ (r + 1 - t) * ∑ k ∈ Finset.range t, a ^ k := by
      rw [← Finset.sum_range_reflect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      rw [Nat.dist_eq_sub_of_le_right (by omega), ← pow_add]
      congr 1
      omega
    rw [hC, mul_left_comm, mul_neg_geom_sum]
    nlinarith [mul_nonneg (sub_nonneg.2 (hpow (r + 1 - t)).2) (sub_nonneg.2 (hpow t).2), hpow t]
  obtain ⟨m, rfl⟩ : ∃ m, t = r + 1 + m := ⟨t - (r + 1), by omega⟩
  -- Split the times `s ≤ r` and `s > r` into two geometric sums.
  have hA : ∑ s ∈ Finset.range (r + 1), a ^ Nat.dist r s =
      ∑ k ∈ Finset.range (r + 1), a ^ k := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [Nat.dist_eq_sub_of_le_right (by omega)]
    congr 1
    omega
  have hB : ∑ i ∈ Finset.range m, a ^ Nat.dist r (r + 1 + i) =
      a * ∑ k ∈ Finset.range m, a ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.dist_eq_sub_of_le (by omega), show r + 1 + i - r = i + 1 by omega, pow_succ']
  rw [Finset.sum_range_add, hA, hB, mul_add, mul_neg_geom_sum, mul_left_comm, mul_neg_geom_sum]
  rcases le_or_gt 0 a with ha | ha
  · nlinarith [pow_nonneg ha (r + 1), pow_nonneg ha m]
  · -- For `a < 0`, `-a ^ (r + 1) ≤ -a` and `-a * a ^ m ≤ -a ≤ 1`.
    nlinarith [pow_succ' a r, mul_nonneg (neg_nonneg.2 ha.le) (sub_nonneg.2 (hpow r).2),
      mul_nonneg (neg_nonneg.2 ha.le) (sub_nonneg.2 (hpow m).2)]

end TauCeti
