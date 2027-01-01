/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
import TauCeti.Algebra.Order.BigOperators.Sum.WeightedComparison
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Sums of a sequence and of its binomial averages

Let `B n` have the binomial law `Bin(n, 1/2)`. Its mean is `n / 2`, so for a bounded sequence `s`
one expects `∑_{N₁ < k ≤ N₂} s k` to be close to `½ ∑_{2 N₁ < n ≤ 2 N₂} E[s (B n)]`: each `k` is the
value of `B n` for about two of the indices `n`. This file bounds the difference by the
probabilities that `B n` leaves the interval `(N₁, N₂]`, and bounds the sum of these probabilities
by a multiple of `N₂ ^ (2 / 3)`. This is `o(N₂)`, hence of smaller order than the number of terms if
`N₂ - N₁` is at least a fixed proportion of `N₂`.

In terms of random walks, `E[s (B n)]` arises when each step of a walk is replaced by no step with
probability `1/2`. The comparison transfers statements about sums over the index `n` from the
lazy walk, whose step law is aperiodic, to the original one.

## Main results

* `TauCeti.Probability.abs_sum_Ioc_sub_half_sum_integral_binomial_half_le`: the comparison.
* `TauCeti.Probability.sum_binomial_half_real_compl_Ioc_le`: the bound for the error.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- Averages under `Bin(n, 1/2)`, summed over indices `n ≤ N`, as one weighted sum. -/
private theorem sum_integral_binomial_half_eq {t : Finset ℕ} {N : ℕ} (ht : ∀ n ∈ t, n ≤ N)
    (f : ℕ → ℝ) :
    ∑ n ∈ t, ∫ k, f k ∂Bin(n, unitInterval.half) =
      ∑ k ∈ Finset.Iic N, (∑ n ∈ t, Bin(n, unitInterval.half).real {k}) * f k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [integral_binomial, binomial_real_singleton, smul_eq_mul]
  refine Finset.sum_subset (Finset.Iic_subset_Iic.2 (ht n hn)) fun k _ hk ↦ ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]
  simp

/-- A combination of two masses under `Bin(n, 1/2)` as one average. -/
private theorem mul_binomial_half_real_add_eq_integral (n : ℕ) (S T : Set ℕ) (A B : ℝ) :
    B * Bin(n, unitInterval.half).real S + A * Bin(n, unitInterval.half).real T =
      ∫ k, (S.indicator (fun _ ↦ B) k + T.indicator (fun _ ↦ A) k) ∂Bin(n, unitInterval.half) := by
  rw [integral_add (integrable_binomial _) (integrable_binomial _),
    integral_indicator_const _ .of_discrete, integral_indicator_const _ .of_discrete,
    smul_eq_mul, smul_eq_mul, mul_comm B, mul_comm A]

/-- **Sums of a sequence and of its binomial averages.** Let `s` be a sequence with `s k ≥ 0` for
`k ≤ 2 N₂`, `s k ≤ A` for `k ≤ m` and `s k ≤ B` for `m < k ≤ 2 N₂`, where `m ≤ N₁`. Then
`∑_{N₁ < k ≤ N₂} s k` differs from half the sum of the averages of `s` under `Bin(n, 1/2)`,
`2 N₁ < n ≤ 2 N₂`, by at most half the sum of
`B P(Bin(n, 1/2) ∉ (N₁, N₂]) + A P(Bin(n, 1/2) ≤ m)`. -/
theorem abs_sum_Ioc_sub_half_sum_integral_binomial_half_le {s : ℕ → ℝ} {A B : ℝ} {m N₁ N₂ : ℕ}
    (hm : m ≤ N₁) (hs : ∀ k ≤ 2 * N₂, 0 ≤ s k) (hA : ∀ k ≤ m, s k ≤ A)
    (hB : ∀ k, m < k → k ≤ 2 * N₂ → s k ≤ B) :
    |∑ k ∈ Finset.Ioc N₁ N₂, s k -
        (∑ n ∈ Finset.Ioc (2 * N₁) (2 * N₂), ∫ k, s k ∂Bin(n, unitInterval.half)) / 2| ≤
      (∑ n ∈ Finset.Ioc (2 * N₁) (2 * N₂), (B * Bin(n, unitInterval.half).real (Ioc N₁ N₂)ᶜ +
        A * Bin(n, unitInterval.half).real (Iic m))) / 2 := by
  rcases le_or_gt N₂ N₁ with hN | hN
  · simp [Finset.Ioc_eq_empty_of_le hN, Finset.Ioc_eq_empty_of_le (Nat.mul_le_mul_left 2 hN)]
  have hA0 : 0 ≤ A := (hs 0 (Nat.zero_le _)).trans (hA 0 m.zero_le)
  have hB0 : 0 ≤ B := (hs N₂ (by lia)).trans (hB N₂ (by lia) (by lia))
  have hsum := sum_integral_binomial_half_eq (t := Finset.Ioc (2 * N₁) (2 * N₂))
    (N := 2 * N₂) fun n hn ↦ (Finset.mem_Ioc.1 hn).2
  have hMR : Finset.Ioc N₁ N₂ ⊆ Finset.Iic (2 * N₂) := fun k hk ↦ by
    simp only [Finset.mem_Ioc, Finset.mem_Iic] at *
    omega
  have hmass := hsum fun _ ↦ 1
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul, mul_one] at hmass
  rw [hsum]
  have hhalf : 0 < unitInterval.half := unitInterval.coe_pos.1 (by simp)
  have hcmp := Finset.abs_mul_sum_sub_sum_mul_le (c := 2) hMR (B := B)
    (W := fun k ↦ ∑ n ∈ Finset.Ioc (2 * N₁) (2 * N₂), Bin(n, unitInterval.half).real {k})
    (U := fun k ↦ B + (Iic m).indicator (fun _ ↦ A) k)
    (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    (fun k _ ↦ (Finset.sum_binomial_real_singleton_le_inv _ hhalf k).trans_eq (by simp)) ?_
    (fun k hk ↦ hs k (Finset.mem_Iic.1 hk)) (fun k hk ↦ ?_)
    (fun k _ ↦ le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ hA0) k)) fun k hk ↦ ?_
  · have hdiv (x y : ℝ) : |x - y / 2| = |2 * x - y| / 2 := by
      rw [show x - y / 2 = (2 * x - y) / 2 by ring, abs_div, abs_two]
    rw [hdiv]
    refine div_le_div_of_nonneg_right (hcmp.trans ?_) zero_le_two
    -- Both sides are sums of averages of the function `B 1_{(N₁, N₂]ᶜ} + A 1_{[0, m]}`.
    simp only [mul_binomial_half_real_add_eq_integral]
    rw [hsum, ← Finset.sum_sdiff hMR]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun k hk ↦ ?_)
      (Finset.sum_nonneg fun k _ ↦ ?_)
    · rw [indicator_of_mem (s := (Ioc N₁ N₂)ᶜ)
        (fun h ↦ (Finset.mem_sdiff.1 hk).2 (Finset.mem_Ioc.2 h))]
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        (add_nonneg (indicator_nonneg (fun _ _ ↦ hB0) k) (indicator_nonneg (fun _ _ ↦ hA0) k))
  · rw [← hmass, Nat.card_Ioc, ← Nat.mul_sub]
    push_cast
    ring
  · rw [Finset.mem_Ioc] at hk
    exact hB k (by omega) (by omega)
  · by_cases hkm : k ≤ m
    · rw [indicator_of_mem (mem_Iic.2 hkm)]
      exact (hA k hkm).trans (le_add_of_nonneg_left hB0)
    · rw [indicator_of_notMem (by simpa using hkm), add_zero]
      exact hB k (not_le.1 hkm) (Finset.mem_Iic.1 (Finset.mem_sdiff.1 hk).1)

/-- If `n / 2` lies in `(N₁, N₂]` at distance at least `d` from the end points, then `Bin(n, 1/2)`
leaves the interval with probability at most `N₂ / (2 d ^ 2)`. -/
private theorem binomial_half_real_compl_Ioc_le_div_sq {n N₁ N₂ : ℕ} {d : ℝ} (hd : 0 < d)
    (h₁ : 2 * N₁ + 2 * d ≤ n) (h₂ : n + 2 * d ≤ 2 * N₂) :
    Bin(n, unitInterval.half).real (Ioc N₁ N₂)ᶜ ≤ N₂ / 2 / d ^ 2 := by
  refine (measureReal_mono fun k hk ↦ ?_).trans
    ((binomial_real_abs_sub_ge_le_div_sq n _ hd).trans ?_)
  · rw [mem_ofPred_eq, unitInterval.coe_half, le_abs]
    rcases le_or_gt k N₁ with hk1 | hk1
    · have : (k : ℝ) ≤ N₁ := Nat.cast_le.2 hk1
      exact .inr (by linarith)
    · have : (N₂ : ℝ) < k := Nat.cast_lt.2 (not_le.1 fun h ↦ hk ⟨hk1, h⟩)
      exact .inl (by linarith)
  · rw [unitInterval.coe_half]
    gcongr
    linarith

/-- The probabilities that `Bin(n, 1/2)` leaves the interval `(N₁, N₂]`, for `2 N₁ < n ≤ 2 N₂`, add
up to at most `5 N₂ ^ (2 / 3) + 4`. -/
theorem sum_binomial_half_real_compl_Ioc_le (N₁ N₂ : ℕ) :
    ∑ n ∈ Finset.Ioc (2 * N₁) (2 * N₂), Bin(n, unitInterval.half).real (Ioc N₁ N₂)ᶜ ≤
      5 * (N₂ : ℝ) ^ (2 / 3 : ℝ) + 4 := by
  rcases N₂.eq_zero_or_pos with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N₂ := Nat.cast_pos.2 hN
  set r : ℝ := (N₂ : ℝ) ^ (2 / 3 : ℝ)
  have hr : 0 < r := by positivity
  set d := ⌈r⌉₊
  have hd : r ≤ d := Nat.le_ceil r
  have hd1 : (d : ℝ) < r + 1 := Nat.ceil_lt_add_one hr.le
  have hd0 : (0 : ℝ) < d := hr.trans_le hd
  -- Within `2 d` of an end point the probability is at most one.
  set E := Finset.Ioc (2 * N₁) (2 * N₁ + 2 * d) ∪ Finset.Ioc (2 * N₂ - 2 * d) (2 * N₂)
  have hbound (n : ℕ) (hn : n ∈ Finset.Ioc (2 * N₁) (2 * N₂)) :
      Bin(n, unitInterval.half).real (Ioc N₁ N₂)ᶜ ≤ (if n ∈ E then 1 else 0) + N₂ / 2 / r ^ 2 := by
    rw [Finset.mem_Ioc] at hn
    split_ifs with hE
    · exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
    rw [zero_add]
    simp only [E, Finset.mem_union, Finset.mem_Ioc] at hE
    have h1 : (2 * N₁ + 2 * d : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * N₁ + 2 * d ≤ n)
    have h2 : (n + 2 * d : ℝ) ≤ 2 * N₂ := by exact_mod_cast (by omega : n + 2 * d ≤ 2 * N₂)
    refine (binomial_half_real_compl_Ioc_le_div_sq hd0 h1 h2).trans ?_
    gcongr
  have hEcard : ∑ n ∈ Finset.Ioc (2 * N₁) (2 * N₂), (if n ∈ E then (1 : ℝ) else 0) ≤ 4 * d := by
    rw [Finset.sum_boole]
    have h : ((Finset.Ioc (2 * N₁) (2 * N₂)).filter (· ∈ E)).card ≤ 4 * d := by
      refine (Finset.card_le_card (t := E) fun n h ↦ (Finset.mem_filter.1 h).2).trans
        ((Finset.card_union_le _ _).trans ?_)
      simp only [Nat.card_Ioc]
      omega
    exact_mod_cast h
  have hrr : (N₂ : ℝ) * (N₂ / r ^ 2) = r := by
    have : r ^ 3 = (N₂ : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hN'.le, ← Real.rpow_natCast]
      norm_num
    field_simp
    exact this.symm
  calc _ ≤ ∑ n ∈ Finset.Ioc (2 * N₁) (2 * N₂), ((if n ∈ E then 1 else 0) + N₂ / 2 / r ^ 2) :=
        Finset.sum_le_sum hbound
    _ ≤ 4 * d + 2 * N₂ * (N₂ / 2 / r ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        gcongr
        exact_mod_cast Nat.sub_le _ _
    _ ≤ 5 * r + 4 := by
        have : 2 * (N₂ : ℝ) * (N₂ / 2 / r ^ 2) = r := by
          linear_combination hrr
        linarith

end TauCeti.Probability
