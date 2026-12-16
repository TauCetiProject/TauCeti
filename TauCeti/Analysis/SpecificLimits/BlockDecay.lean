/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Sums of antitone sequences with geometric block decay

If an antitone real sequence `u` satisfies `u (k * T) ≤ 2⁻ᵏ` for every `k`, then on each block
`[k T, (k + 1) T)` it is at most `2⁻ᵏ`, so its partial sums are at most `T Σ_k 2⁻ᵏ ≤ 2 T`. This
is the shape of the bound on the distance between starts of a Markov chain under a mixing-time
bound.

## Main results

* `Antitone.sum_range_le_of_le_half_pow`: the partial sums are at most `2 T`.
* `Antitone.summable_of_le_half_pow`: a nonnegative such sequence is summable.
* `Antitone.tsum_le_of_le_half_pow`: its sum is at most `2 T`.
-/

public section

open Finset

/-- **Block decay bounds the partial sums.** If `u` is antitone and `u (k * T) ≤ 2⁻ᵏ` for every
`k`, then the partial sums of `u` are at most `2 T`. For `T = 0` the hypothesis forces `u ≤ 0`. -/
theorem Antitone.sum_range_le_of_le_half_pow {u : ℕ → ℝ} (hu : Antitone u) {T : ℕ}
    (hT : ∀ k, u (k * T) ≤ (1 / 2) ^ k) (n : ℕ) :
    ∑ t ∈ range n, u t ≤ 2 * T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT0
  · -- `u 0 ≤ 2⁻ᵏ` for every `k`, so `u 0 ≤ 0` and `u ≤ 0`.
    have hu0 : u 0 ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using (hT k).trans_lt hk
    simpa using sum_nonpos fun t _ ↦ (hu (Nat.zero_le t)).trans hu0
  -- `u t ≤ 2^(-⌊t / T⌋)`, and the right side sums to `T 2⁻ᵏ` on the block `[k T, (k + 1) T)`.
  have huv (t : ℕ) : u t ≤ (1 / 2) ^ (t / T) := (hu (Nat.div_mul_le_self t T)).trans (hT (t / T))
  have hval (k j : ℕ) (hj : j ∈ range T) : (1 / 2 : ℝ) ^ ((T * k + j) / T) = (1 / 2) ^ k := by
    rw [Nat.mul_add_div hT0, Nat.div_eq_of_lt (mem_range.1 hj), add_zero]
  have hblock (K : ℕ) :
      ∑ t ∈ range (K * T), (1 / 2 : ℝ) ^ (t / T) = ∑ k ∈ range K, T * (1 / 2 : ℝ) ^ k := by
    rw [mul_comm, sum_range_mul_eq_sum_sum]
    exact sum_congr rfl fun k _ ↦ by
      rw [sum_congr rfl (hval k), sum_const, card_range, nsmul_eq_mul]
  calc ∑ t ∈ range n, u t ≤ ∑ t ∈ range n, (1 / 2 : ℝ) ^ (t / T) := sum_le_sum fun t _ ↦ huv t
    _ ≤ ∑ t ∈ range (n * T), (1 / 2 : ℝ) ^ (t / T) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_mul_of_pos_right n hT0))
          fun t _ _ ↦ by positivity
    _ = T * ∑ k ∈ range n, (1 / 2 : ℝ) ^ k := by rw [hblock, mul_sum]
    _ ≤ T * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (Nat.cast_nonneg T)
    _ = 2 * T := mul_comm _ _

/-- **Block decay gives a summable sequence.** If `u` is antitone and nonnegative and
`u (k * T) ≤ 2⁻ᵏ` for every `k`, then `u` is summable. -/
theorem Antitone.summable_of_le_half_pow {u : ℕ → ℝ} (hu : Antitone u) (h0 : ∀ t, 0 ≤ u t)
    {T : ℕ} (hT : ∀ k, u (k * T) ≤ (1 / 2) ^ k) : Summable u :=
  summable_of_sum_range_le h0 (hu.sum_range_le_of_le_half_pow hT)

/-- **Block decay bounds the sum.** If `u` is antitone and `u (k * T) ≤ 2⁻ᵏ` for every `k`, then
`Σ_t u t ≤ 2 T` (the sum is the junk value `0` if `u` is not summable). -/
theorem Antitone.tsum_le_of_le_half_pow {u : ℕ → ℝ} (hu : Antitone u) {T : ℕ}
    (hT : ∀ k, u (k * T) ≤ (1 / 2) ^ k) : ∑' t, u t ≤ 2 * T := by
  by_cases hs : Summable u
  · exact hs.tsum_le_of_sum_range_le (hu.sum_range_le_of_le_half_pow hT)
  · rw [tsum_eq_zero_of_not_summable hs]
    positivity
