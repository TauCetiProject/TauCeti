/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Sums of a sequence and of its binomial averages

Let `B n` have the binomial law `Bin(n, 1/2)`. Its mean is `n / 2`, so for a bounded sequence `s`
one expects `∑_{N₁ < k ≤ N₂} s k` to be close to `½ ∑_{2 N₁ < n ≤ 2 N₂} E[s (B n)]`: each `k` is the
value of `B n` for about two of the indices `n`. This file bounds the difference by the
probabilities that `B n` leaves the interval `(N₁, N₂]`, and bounds the sum of these probabilities
by a multiple of `N₂ ^ (2 / 3)`, which is of smaller order than the number of terms.

In terms of random walks, `E[s (B n)]` arises when each step of a walk is replaced by no step with
probability `1/2`. The comparison transfers statements about sums over the index `n` from the
lazy walk, whose step law is aperiodic, to the original one.

## Main results

* `TauCeti.Probability.sum_binomial_half_real_singleton_le_two`: for each `k`, the
  probabilities `P(B n = k)` over any finite set of indices `n` add up to at most `2`.
* `TauCeti.Probability.abs_sum_Ioc_sub_half_sum_integral_binomial_half_le`: the comparison.
* `TauCeti.Probability.sum_binomial_half_real_compl_Ioc_le`: the bound for the error.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- The masses of the binomial laws with parameter `1/2` satisfy Pascal's rule. -/
private theorem binomial_half_real_singleton_succ (n k : ℕ) :
    Bin(n + 1, unitInterval.half).real {k + 1} =
      (Bin(n, unitInterval.half).real {k} + Bin(n, unitInterval.half).real {k + 1}) / 2 := by
  rw [binomial_half_real_singleton, binomial_half_real_singleton, binomial_half_real_singleton,
    Nat.choose_succ_succ, pow_succ]
  push_cast
  field_simp

/-- For each `k`, the probabilities `P(Bin(n, 1/2) = k)`, over any finite set of indices `n`, add up
to at most `2`. -/
theorem sum_binomial_half_real_singleton_le_two (t : Finset ℕ) (k : ℕ) :
    ∑ n ∈ t, Bin(n, unitInterval.half).real {k} ≤ 2 := by
  have hmono (k M : ℕ) : ∑ n ∈ Finset.range M, Bin(n, unitInterval.half).real {k + 1} ≤
      ∑ n ∈ Finset.range M, Bin(n, unitInterval.half).real {k} := by
    induction M with
    | zero => simp
    | succ M ih =>
      have h0 : 0 ≤ Bin(M, unitInterval.half).real {k} := measureReal_nonneg
      have h1 : Bin(0, unitInterval.half).real {k + 1} = 0 := by simp [binomial_zero]
      rw [Finset.sum_range_succ', h1, add_zero, Finset.sum_range_succ]
      simp only [binomial_half_real_singleton_succ, ← Finset.sum_div, Finset.sum_add_distrib]
      linarith
  have hzero (M : ℕ) : ∑ n ∈ Finset.range M, Bin(n, unitInterval.half).real {0} ≤ 2 := by
    have h (n : ℕ) : Bin(n, unitInterval.half).real {0} = (1 / 2 : ℝ) ^ n := by
      rw [binomial_real_zero, unitInterval.coe_half]
      norm_num
    simp only [h]
    exact sum_geometric_two_le M
  have hrange (M : ℕ) : ∑ n ∈ Finset.range M, Bin(n, unitInterval.half).real {k} ≤ 2 := by
    induction k with
    | zero => exact hzero M
    | succ k ih => exact (hmono k M).trans ih
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun n hn ↦ Finset.mem_range_succ_iff.2 (Finset.le_sup (f := id) hn))
    fun _ _ _ ↦ measureReal_nonneg).trans (hrange (t.sup id + 1))

/-- Let `0 ≤ W ≤ 2` be weights on a finite set `R` of total mass `2 #M`, `M ⊆ R`. If `0 ≤ s ≤ B` on
`M` and `0 ≤ s ≤ B + E` on `R \ M`, the sum of `s` over `M` differs from `½ ∑_R W s` by at most half
the sum of `W (B + E)` over `R \ M`. -/
private theorem abs_sum_sub_half_sum_mul_le {R M : Finset ℕ} (hMR : M ⊆ R) {W s E : ℕ → ℝ}
    {B : ℝ} (hW0 : ∀ k, 0 ≤ W k) (hW2 : ∀ k, W k ≤ 2) (hW : ∑ k ∈ R, W k = 2 * M.card)
    (hs : ∀ k, 0 ≤ s k) (hB : ∀ k ∈ M, s k ≤ B) (hE0 : ∀ k, 0 ≤ E k)
    (hE : ∀ k ∈ R \ M, s k ≤ B + E k) :
    |∑ k ∈ M, s k - (∑ k ∈ R, W k * s k) / 2| ≤ (∑ k ∈ R \ M, W k * (B + E k)) / 2 := by
  have hsplit (f : ℕ → ℝ) : ∑ k ∈ R, f k = ∑ k ∈ R \ M, f k + ∑ k ∈ M, f k :=
    (Finset.sum_sdiff hMR).symm
  have hout : ∑ k ∈ R \ M, W k * s k ≤ ∑ k ∈ R \ M, W k * (B + E k) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hE k hk) (hW0 k)
  have hout0 : 0 ≤ ∑ k ∈ R \ M, W k * s k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hW0 k) (hs k)
  have hin : 0 ≤ ∑ k ∈ M, (2 - W k) * s k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.2 (hW2 k)) (hs k)
  have hin' : ∑ k ∈ M, (2 - W k) * s k ≤ ∑ k ∈ M, (2 - W k) * B :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hB k hk) (sub_nonneg.2 (hW2 k))
  -- The mass that `W` misses on `M` is its mass outside `M`.
  have hmass : ∑ k ∈ M, (2 - W k) * B = ∑ k ∈ R \ M, W k * B := by
    rw [hsplit] at hW
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linear_combination -B * hW
  have hle : ∑ k ∈ R \ M, W k * B ≤ ∑ k ∈ R \ M, W k * (B + E k) :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hE0 k)) (hW0 k)
  have hexp : ∑ k ∈ M, (2 - W k) * s k = 2 * ∑ k ∈ M, s k - ∑ k ∈ M, W k * s k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit fun k ↦ W k * s k]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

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

/-- **Sums of a sequence and of its binomial averages.** Let `s ≥ 0` be a sequence with `s k ≤ A`
for `k ≤ m` and `s k ≤ B` for `m < k ≤ 2 N₂`, where `m ≤ N₁`. Then `∑_{N₁ < k ≤ N₂} s k` differs
from half the sum of the averages of `s` under `Bin(n, 1/2)`, `2 N₁ < n ≤ 2 N₂`, by at most half the
sum of `B P(Bin(n, 1/2) ∉ (N₁, N₂]) + A P(Bin(n, 1/2) ≤ m)`. -/
theorem abs_sum_Ioc_sub_half_sum_integral_binomial_half_le {s : ℕ → ℝ} {A B : ℝ} {m N₁ N₂ : ℕ}
    (hm : m ≤ N₁) (hB0 : 0 ≤ B) (hs : ∀ k, 0 ≤ s k) (hA : ∀ k ≤ m, s k ≤ A)
    (hB : ∀ k, m < k → k ≤ 2 * N₂ → s k ≤ B) :
    |∑ k ∈ Finset.Ioc N₁ N₂, s k -
        (∑ n ∈ Finset.Ioc (2 * N₁) (2 * N₂), ∫ k, s k ∂Bin(n, unitInterval.half)) / 2| ≤
      (∑ n ∈ Finset.Ioc (2 * N₁) (2 * N₂), (B * Bin(n, unitInterval.half).real (Ioc N₁ N₂)ᶜ +
        A * Bin(n, unitInterval.half).real (Iic m))) / 2 := by
  have hA0 : 0 ≤ A := (hs 0).trans (hA 0 m.zero_le)
  have hsum := sum_integral_binomial_half_eq (t := Finset.Ioc (2 * N₁) (2 * N₂))
    (N := 2 * N₂) fun n hn ↦ (Finset.mem_Ioc.1 hn).2
  have hMR : Finset.Ioc N₁ N₂ ⊆ Finset.Iic (2 * N₂) := fun k hk ↦ by
    simp only [Finset.mem_Ioc, Finset.mem_Iic] at *
    omega
  have hmass := hsum fun _ ↦ 1
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul, mul_one] at hmass
  rw [hsum]
  refine (abs_sum_sub_half_sum_mul_le hMR (B := B) (E := (Iic m).indicator fun _ ↦ A)
    (fun k ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    (sum_binomial_half_real_singleton_le_two _) ?_ hs (fun k hk ↦ ?_)
    (indicator_nonneg fun _ _ ↦ hA0) fun k hk ↦ ?_).trans ?_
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
  · -- Both sides are sums of averages of the function `B 1_{(N₁, N₂]ᶜ} + A 1_{[0, m]}`.
    have hP (n : ℕ) : B * Bin(n, unitInterval.half).real (Ioc N₁ N₂)ᶜ +
        A * Bin(n, unitInterval.half).real (Iic m) = ∫ k, ((Ioc N₁ N₂)ᶜ.indicator (fun _ ↦ B) k +
          (Iic m).indicator (fun _ ↦ A) k) ∂Bin(n, unitInterval.half) := by
      rw [integral_add (integrable_binomial _) (integrable_binomial _),
        integral_indicator_const _ .of_discrete, integral_indicator_const _ .of_discrete,
        smul_eq_mul, smul_eq_mul, mul_comm B, mul_comm A]
    simp only [hP]
    rw [hsum, ← Finset.sum_sdiff hMR]
    refine div_le_div_of_nonneg_right (le_add_of_le_of_nonneg (Finset.sum_le_sum fun k hk ↦ ?_)
      (Finset.sum_nonneg fun k _ ↦ ?_)) zero_le_two
    · rw [indicator_of_mem (s := (Ioc N₁ N₂)ᶜ)
        (fun h ↦ (Finset.mem_sdiff.1 hk).2 (Finset.mem_Ioc.2 h))]
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        (add_nonneg (indicator_nonneg (fun _ _ ↦ hB0) k) (indicator_nonneg (fun _ _ ↦ hA0) k))

/-- **Chebyshev's inequality for `Bin(n, 1/2)`.** -/
private theorem binomial_half_real_le_div_sq (n : ℕ) {d : ℝ} (hd : 0 < d) :
    Bin(n, unitInterval.half).real {k | d ≤ |(k : ℝ) - n / 2|} ≤ n / 4 / d ^ 2 := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, unitInterval.half) Bin(n, unitInterval.half) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hvar := variance_of_hasLaw_binomial hcast
  have hint := integral_of_hasLaw_binomial hcast
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 Bin(n, unitInterval.half) :=
    (memLp_two_iff_integrable_sq .of_discrete).2 (integrable_binomial _)
  have h := meas_ge_le_variance_div_sq hmem hd
  rw [hvar, hint, unitInterval.coe_half] at h
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  convert h using 2
  · ext k
    rw [mem_ofPred_eq, mem_ofPred_eq, show (k : ℝ) - n / 2 = k - 1 / 2 * n by ring]
  · ring_nf

/-- If `n / 2` lies in `(N₁, N₂]` at distance at least `d` from the end points, then `Bin(n, 1/2)`
leaves the interval with probability at most `N₂ / (2 d ^ 2)`. -/
private theorem binomial_half_real_compl_Ioc_le_div_sq {n N₁ N₂ : ℕ} {d : ℝ} (hd : 0 < d)
    (h₁ : 2 * N₁ + 2 * d ≤ n) (h₂ : n + 2 * d ≤ 2 * N₂) :
    Bin(n, unitInterval.half).real (Ioc N₁ N₂)ᶜ ≤ N₂ / 2 / d ^ 2 := by
  refine (measureReal_mono fun k hk ↦ ?_).trans ((binomial_half_real_le_div_sq n hd).trans ?_)
  · rw [mem_ofPred_eq, le_abs]
    rcases le_or_gt k N₁ with hk1 | hk1
    · have : (k : ℝ) ≤ N₁ := Nat.cast_le.2 hk1
      exact .inr (by linarith)
    · have : (N₂ : ℝ) < k := Nat.cast_lt.2 (not_le.1 fun h ↦ hk ⟨hk1, h⟩)
      exact .inl (by linarith)
  · have : (n : ℝ) / 4 ≤ N₂ / 2 := by linarith
    gcongr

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
