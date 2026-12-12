/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ExponentialSum.VanDerCorput
import TauCeti.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large sums force many large correlations

For a sequence bounded by one on the first N terms, a sum of norm at least δN
forces at least 3δ²H/20 − 1/2 lags below H to have correlation of norm at least
δ²N/4. It suffices that 4H ≤ N, independently of δ.

The range form of the existing van der Corput estimate counts pairs without
wraparound. In the limit, if every fixed positive lag has correlation average
tending to zero, the original averages tend to zero as well.

## References

* T. Tao, *Higher Order Fourier Analysis*, Lemma 1.1.6 and Exercise 1.1.20.
-/

public section

open Finset Filter
open scoped ComplexConjugate Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Van der Corput's weighted estimate indexed from zero, with the overlap
of the original range and its translate expressed by natural subtraction. -/
theorem sq_mul_norm_sum_range_sq_le_sum_norm (b : ℕ → 𝕜) {N H : ℕ} (hHN : H ≤ N) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ range N, b n‖ ^ 2 ≤
      (N + H - 1 : ℝ) * (H * ∑ n ∈ range N, ‖b n‖ ^ 2 +
        2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) *
          ‖∑ n ∈ range (N - h), b (n + h) * conj (b n)‖) := by
  let c (n : ℤ) := b (n - 1).toNat
  have ha := sq_mul_norm_sum_Ioc_sq_le_sum_norm c 0 N H
  have hcorr (h : ℕ) (hh : h ∈ Ico 1 H) :
      ∑ n ∈ Ioc (0 : ℤ) (↑N - h), c (n + h) * conj (c n) =
        ∑ n ∈ range (N - h), b (n + h) * conj (b n) := by
    rw [← Int.natCast_sub ((mem_Ico.mp hh).2.le.trans hHN), sum_Ioc_zero_natCast_eq_sum_range]
    refine sum_congr rfl fun n _ ↦ ?_
    have he : (((n : ℤ) + 1 + h) - 1).toNat = n + h := by omega
    simp only [c, he, add_sub_cancel_right, Int.toNat_natCast]
  simp only [zero_add, sum_Ioc_zero_natCast_eq_sum_range] at ha
  have he : ∑ h ∈ Ico 1 H, ((H : ℝ) - h) *
      ‖∑ n ∈ Ioc (0 : ℤ) (↑N - h), c (n + h) * conj (c n)‖ =
      ∑ h ∈ Ico 1 H, ((H : ℝ) - h) *
        ‖∑ n ∈ range (N - h), b (n + h) * conj (b n)‖ :=
    sum_congr rfl fun h hh ↦ by rw [hcorr h hh]
  rw [he] at ha
  simpa [c] using ha

private theorem sum_bound_of_filter (s : Finset ℕ) (f : ℕ → ℝ) (t M : ℝ)
    (ht : 0 ≤ t) (hf : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, f i ≤ s.card * t + (s.filter fun i ↦ t ≤ f i).card * M := by
  calc
    _ ≤ ∑ i ∈ s, (t + if t ≤ f i then M else 0) := by
      refine sum_le_sum fun i hi ↦ ?_
      split_ifs with h
      · exact (hf i hi).trans (le_add_of_nonneg_left ht)
      · simpa using (not_le.mp h).le
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp

private theorem lag_arithmetic {N H δ K : ℝ} (hN : 0 < N) (hH : 0 < H)
    (h : H ^ 2 * (δ * N) ^ 2 ≤
      5 * N / 4 * (H * N + 2 * (H * (H * (δ ^ 2 * N / 4) + K * N)))) :
    3 / 20 * δ ^ 2 * H - 1 / 2 ≤ K := by
  apply le_of_mul_le_mul_left _ (show 0 < 5 / 2 * H * N ^ 2 by positivity)
  linarith only [h]

/-- A large sum forces many large correlations at positive lags below H.
Only the values in the original range need to be bounded by one. -/
theorem weyl_sum_lag_count {N H : ℕ} (b : ℕ → 𝕜) (hb : ∀ n < N, ‖b n‖ ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hH : 1 ≤ H) (hHN : 4 * H ≤ N)
    (hlarge : δ * N ≤ ‖∑ n ∈ range N, b n‖) :
    3 / 20 * δ ^ 2 * H - 1 / 2 ≤
      ((Ico 1 H).filter fun h ↦ δ ^ 2 * N / 4 ≤
        ‖∑ n ∈ range (N - h), b (n + h) * conj (b n)‖).card := by
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hsub : (4 : ℝ) * H ≤ N := by exact_mod_cast hHN
  have hn : (0 : ℝ) < N := by linarith
  have hs : H ≤ N := by omega
  let C (h : ℕ) := ‖∑ n ∈ range (N - h), b (n + h) * conj (b n)‖
  have hc (h : ℕ) : C h ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ range (N - h), (1 : ℝ) := by
        apply sum_le_sum
        intro n hn'
        rw [norm_mul, RCLike.norm_conj]
        have := mem_range.mp hn'
        exact (mul_le_mul_of_nonneg_right (hb _ (by omega)) (norm_nonneg _)).trans
          (by rw [one_mul]; exact hb _ (by omega))
      _ ≤ N := by simp
  have hsq : ∑ n ∈ range N, ‖b n‖ ^ 2 ≤ (N : ℝ) := by
    refine (sum_le_sum (s := range N) (g := fun _ ↦ (1 : ℝ)) fun n hi ↦ ?_).trans (by simp)
    exact pow_le_one₀ (norm_nonneg _) (hb n (mem_range.mp hi))
  have hcard : ((Ico 1 H).card : ℝ) ≤ H := by exact_mod_cast (show (Ico 1 H).card ≤ H by simp)
  have hc' := (sum_bound_of_filter (Ico 1 H) C (δ ^ 2 * N / 4) N
    (by positivity) (fun i _ ↦ hc i)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hcard (by positivity)) _)
  have hweighted : ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * C h ≤ H * ∑ h ∈ Ico 1 H, C h := by
    rw [mul_sum]
    exact sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_right
      (sub_le_self _ (Nat.cast_nonneg _)) (norm_nonneg _)
  apply lag_arithmetic hn (by linarith : 0 < (H : ℝ))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlarge 2)
    (sq_nonneg (H : ℝ))).trans ((sq_mul_norm_sum_range_sq_le_sum_norm b hs).trans ?_)
  refine mul_le_mul (by linarith) ?_ ?_ (by positivity)
  · exact add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
      (mul_le_mul_of_nonneg_left (hweighted.trans
        (mul_le_mul_of_nonneg_left hc' (by positivity))) (by positivity))
  · apply add_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    apply sum_nonneg
    intro h hh'
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_Ico.mp hh').2.le)) (norm_nonneg _)

/-- Van der Corput's difference test for a sequence in the closed unit ball. -/
theorem tendsto_average_zero_of_lags (b : ℕ → 𝕜) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hc : ∀ h : ℕ, 0 < h → Tendsto (fun n : ℕ ↦
      ((↑(n + 1 : ℕ) : 𝕜)⁻¹ * ∑ i ∈ range (n + 1), b (i + h) * conj (b i))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((↑(n + 1 : ℕ) : 𝕜)⁻¹ * ∑ i ∈ range (n + 1), b i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hd ↦ ?_
  obtain ⟨H, hH⟩ := exists_nat_gt (10 / (3 * δ ^ 2))
  have hh : 0 < H := by exact_mod_cast (show 0 < (H : ℝ) from lt_trans (by positivity) hH)
  have he : 0 < 3 / 20 * δ ^ 2 * H - 1 / 2 := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 3 * δ ^ 2)).mp hH]
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ h ∈ Ico 1 H,
      ‖∑ i ∈ range (n + 1 - h), b (i + h) * conj (b i)‖ < δ ^ 2 * (↑(n + 1 : ℕ)) / 4 := by
    apply (eventually_all_finite (Ico 1 H).finite_toSet).mpr
    intro h hmem
    have ht := (hc h (mem_Ico.mp hmem).1).comp (tendsto_sub_atTop_nat h)
    filter_upwards [Metric.tendsto_nhds.mp ht (δ ^ 2 / 4) (by positivity),
      eventually_ge_atTop h] with n hn hnh
    simp only [Function.comp_apply, dist_zero_right, norm_mul, norm_inv, RCLike.norm_natCast] at hn
    rw [inv_mul_lt_iff₀ (by positivity)] at hn
    rw [show n + 1 - h = n - h + 1 by omega]
    exact hn.trans_le (by
      rw [mul_comm (δ ^ 2), mul_div_assoc]
      gcongr
      omega)
  filter_upwards [hsmall, eventually_ge_atTop (4 * H)] with n hn hnH
  rw [dist_zero_right, norm_mul, norm_inv, RCLike.norm_natCast, inv_mul_lt_iff₀ (by positivity)]
  by_contra! h
  rw [mul_comm] at h
  have hpos := he.trans_le (weyl_sum_lag_count b (fun i _ ↦ hb i) hd.le hh
    (by omega : 4 * H ≤ n + 1) h)
  obtain ⟨i, hi⟩ := card_pos.mp (by exact_mod_cast hpos)
  exact (not_le.mpr (hn i (mem_filter.mp hi).1)) (mem_filter.mp hi).2

end TauCeti
