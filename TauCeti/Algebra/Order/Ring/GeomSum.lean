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
import Mathlib.Tactic.Ring

/-!
# Geometric sums in ordered rings and natural numbers

For a ratio `a ≥ -1` and times `r` and `t`, the two-sided geometric sums satisfy
`(1 - a) Σ_{s < t} a ^ |r - s| ≤ 2`. For `a > 1` the left side is negative. For `r < t` the sum
splits at `s = r` into two one-sided geometric sums, and for `t ≤ r` it is
`a ^ (r + 1 - t) Σ_{k < t} a ^ k`. This bounds the sums of the correlations of a reversible
Markov chain along an eigenvector of its transition matrix.

For a ratio `a ≥ 0` the sequence `t ↦ 1 - a ^ t` is concave and vanishes at `0`, so its slope
`(1 - a ^ t) / t` is antitone: `natCast_mul_one_sub_pow_le`.

For natural numbers, `sum_range_le_of_pow_mul_le` bounds a finite sum by `D` when its
terms read from right to left are bounded by `D / p`, `D / p²`, and so on for `p ≥ 2`.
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
  -- For `t ≤ r + 1` the sum is `a ^ (r + 1 - t) Σ_{k < t} a ^ k`.
  have hC (t : ℕ) (ht : t ≤ r + 1) : ∑ s ∈ Finset.range t, a ^ Nat.dist r s =
      a ^ (r + 1 - t) * ∑ k ∈ Finset.range t, a ^ k := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [Nat.dist_eq_sub_of_le_right (by omega), ← pow_add]
    congr 1
    omega
  rcases le_or_gt t r with hr | hr
  · rw [hC t (by omega), mul_left_comm, mul_neg_geom_sum]
    nlinarith [mul_nonneg (sub_nonneg.2 (hpow (r + 1 - t)).2) (sub_nonneg.2 (hpow t).2), hpow t]
  obtain ⟨m, rfl⟩ : ∃ m, t = r + 1 + m := ⟨t - (r + 1), by omega⟩
  -- Split the times `s ≤ r` and `s > r` into two geometric sums.
  have hB : ∑ i ∈ Finset.range m, a ^ Nat.dist r (r + 1 + i) =
      a * ∑ k ∈ Finset.range m, a ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.dist_eq_sub_of_le (by omega), add_assoc, Nat.add_sub_cancel_left, pow_add, pow_one]
  rw [Finset.sum_range_add, hC (r + 1) le_rfl, Nat.sub_self, pow_zero, one_mul, hB, mul_add,
    mul_neg_geom_sum, mul_left_comm, mul_neg_geom_sum]
  rcases le_or_gt 0 a with ha | ha
  · nlinarith [pow_nonneg ha (r + 1), pow_nonneg ha m]
  · -- For `a < 0`, `-a ^ (r + 1) ≤ -a` and `-a * a ^ m ≤ -a ≤ 1`.
    nlinarith [pow_succ' a r, mul_nonneg (neg_nonneg.2 ha.le) (sub_nonneg.2 (hpow r).2),
      mul_nonneg (neg_nonneg.2 ha.le) (sub_nonneg.2 (hpow m).2)]

/-- For `a ≥ 0` the slope `(1 - a ^ t) / t` is antitone in `t`: if `t ≤ m`, then
`t (1 - a ^ m) ≤ m (1 - a ^ t)`. -/
theorem natCast_mul_one_sub_pow_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : R} (ha : 0 ≤ a) {t m : ℕ} (htm : t ≤ m) :
    t * (1 - a ^ m) ≤ m * (1 - a ^ t) := by
  induction m, htm using Nat.le_induction with
  | base => exact le_rfl
  | succ m htm ih =>
    -- Each of the first `t` increments is at least the increment at `m`.
    have h : ∑ i ∈ Finset.range t, a ^ m * (1 - a) ≤ ∑ i ∈ Finset.range t, a ^ i * (1 - a) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i ≤ m := (Finset.mem_range.1 hi).le.trans htm
      rcases le_total a 1 with h1 | h1
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha h1 him) (sub_nonneg.2 h1)
      · exact mul_le_mul_of_nonpos_right (pow_le_pow_right₀ h1 him) (sub_nonpos.2 h1)
    rw [← Finset.sum_mul (Finset.range t) (a ^ ·), geom_sum_mul_neg, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at h
    calc (t : R) * (1 - a ^ (m + 1)) = t * (1 - a ^ m) + t * (a ^ m * (1 - a)) := by ring
      _ ≤ m * (1 - a ^ t) + (1 - a ^ t) := add_le_add ih h
      _ = (m + 1 : ℕ) * (1 - a ^ t) := by rw [Nat.cast_add_one]; ring

/-- If `a j` is bounded by `D / p ^ (m - j)` for `j < m` and `2 ≤ p`,
the sum of the first `m` terms is at most `D`. -/
theorem sum_range_le_of_pow_mul_le {p m D : ℕ} (hp : 2 ≤ p) (a : ℕ → ℕ)
    (h : ∀ j < m, p ^ (m - j) * a j ≤ D) :
    ∑ j ∈ Finset.range m, a j ≤ D := by
  calc
    _ ≤ ∑ j ∈ Finset.range m, D / p ^ (m - j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < p))).mpr
      rw [Nat.mul_comm]
      exact h j (Finset.mem_range.mp hj)
    _ = ∑ i ∈ Finset.Ico 1 (m + 1), D / p ^ i := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_reflect (fun i ↦ D / p ^ i) 0 (Nat.le_succ m)]
      simp
    _ ≤ D / (p - 1) := Nat.geom_sum_Ico_le hp D (m + 1)
    _ ≤ D := Nat.div_le_self _ _

end TauCeti
