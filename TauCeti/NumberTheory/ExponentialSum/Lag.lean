/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ExponentialSum.VanDerCorput
import TauCeti.Algebra.Order.BigOperators.Group.Finset

/-!
# Large sums force many large correlations

For δ ≥ 0 and a sequence bounded by one on the first N terms, a sum of norm at least δN
forces at least 3δ²H/20 − 1/2 positive lags 1 ≤ h < H to have correlation of norm at least
δ²N/4. It suffices that 4H ≤ N, independently of δ.

The range form of the existing van der Corput estimate counts pairs without
wraparound. In the limit, for a globally bounded sequence, if every fixed positive lag
has correlation average
tending to zero, the original averages tend to zero as well.

## References

* T. Tao, *Higher Order Fourier Analysis*, Lemma 1.1.6, the proof of Corollary 1.1.7,
  and Exercise 1.1.20.
-/

public section

open Finset Filter
open scoped ComplexConjugate Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem mul_sq_mul_sub_le_of_sq_mul_sq_le {N H δ K : ℝ} (hN : 0 < N) (hH : 0 < H)
    (h : H ^ 2 * (δ * N) ^ 2 ≤
      5 * N / 4 * (H * N + 2 * (H * (H * (δ ^ 2 * N / 4) + K * N)))) :
    3 / 20 * δ ^ 2 * H - 1 / 2 ≤ K := by
  have hcancel : 0 < 5 / 2 * H * N ^ 2 := by positivity
  apply le_of_mul_le_mul_left _ hcancel
  linarith only [h]

/-- A large sum forces many large correlations at positive lags below H.
Only the values in the original range need to be bounded by one. -/
theorem weyl_sum_lag_count {N H : ℕ} (b : ℕ → 𝕜) (hb : ∀ n < N, ‖b n‖ ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hHN : 4 * H ≤ N)
    (hlarge : δ * N ≤ ‖∑ n ∈ range N, b n‖) :
    3 / 20 * δ ^ 2 * H - 1 / 2 ≤
      ((Ico 1 H).filter fun h ↦ δ ^ 2 * N / 4 ≤
        ‖∑ n ∈ range (N - h), b (n + h) * conj (b n)‖).card := by
  obtain rfl | hH := Nat.eq_zero_or_pos H
  · norm_num
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hsub : (4 : ℝ) * H ≤ N := by exact_mod_cast hHN
  have hn : (0 : ℝ) < N := by linarith
  let C (h : ℕ) := ‖∑ n ∈ range (N - h), b (n + h) * conj (b n)‖
  have hc (h : ℕ) : C h ≤ N := by
    calc
      _ ≤ ∑ _n ∈ range (N - h), (1 : ℝ) := by
        apply norm_sum_le_of_le
        intro n hn'
        rw [norm_mul, RCLike.norm_conj]
        have := mem_range.mp hn'
        exact (mul_le_mul_of_nonneg_right (hb _ (by omega)) (norm_nonneg _)).trans
          (by rw [one_mul]; exact hb _ (by omega))
      _ ≤ N := by simp
  have hsq : ∑ n ∈ range N, ‖b n‖ ^ 2 ≤ (N : ℝ) := by
    simpa using (sum_le_card_nsmul (range N) (fun n ↦ ‖b n‖ ^ 2) 1
      (fun n hi ↦ pow_le_one₀ (norm_nonneg _) (hb n (mem_range.mp hi))))
  have hcard_nat : (Ico 1 H).card ≤ H := by simp
  have hcard : ((Ico 1 H).card : ℝ) ≤ H := by exact_mod_cast hcard_nat
  have hfilter := (Ico 1 H).sum_le_card_nsmul_add_card_filter_nsmul C
    (δ ^ 2 * N / 4) N (by positivity) (fun i _ ↦ hc i)
  simp only [nsmul_eq_mul] at hfilter
  have hc' := hfilter.trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hcard (by positivity)) _)
  have hweighted : ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * C h ≤ H * ∑ h ∈ Ico 1 H, C h := by
    rw [mul_sum]
    exact sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_right
      (sub_le_self _ (Nat.cast_nonneg _)) (norm_nonneg _)
  apply mul_sq_mul_sub_le_of_sq_mul_sq_le hn (by linarith : 0 < (H : ℝ))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlarge 2)
    (sq_nonneg (H : ℝ))).trans ((sq_mul_norm_sum_range_sq_le_sum_norm b (H := H) (N := N)).trans ?_)
  refine mul_le_mul (by linarith) ?_ ?_ (by positivity)
  · exact add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
      (mul_le_mul_of_nonneg_left (hweighted.trans
        (mul_le_mul_of_nonneg_left hc' (by positivity))) (by positivity))
  · apply add_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    apply sum_nonneg
    intro h hh'
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_Ico.mp hh').2.le)) (norm_nonneg _)

private theorem dist_inv_natCast_mul_zero_lt_iff {n : ℕ} (hn : 0 < n) (z : 𝕜) (ε : ℝ) :
    dist ((n : 𝕜)⁻¹ * z) 0 < ε ↔ ‖z‖ < (n : ℝ) * ε := by
  rw [dist_zero_right, norm_mul, norm_inv, RCLike.norm_natCast,
    inv_mul_lt_iff₀ (Nat.cast_pos.mpr hn)]

/-- Van der Corput's difference test for a sequence in the closed unit ball. -/
private theorem tendsto_average_zero_unit (b : ℕ → 𝕜) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hc : ∀ h : ℕ, 0 < h → Tendsto (fun n : ℕ ↦
      ((↑(n + 1 : ℕ) : 𝕜)⁻¹ * ∑ i ∈ range (n + 1), b (i + h) * conj (b i))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((↑(n + 1 : ℕ) : 𝕜)⁻¹ * ∑ i ∈ range (n + 1), b i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hd ↦ ?_
  obtain ⟨H, hH⟩ := exists_nat_gt (10 / (3 * δ ^ 2))
  have he : 0 < 3 / 20 * δ ^ 2 * H - 1 / 2 := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 3 * δ ^ 2)).mp hH]
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ h ∈ Ico 1 H,
      ‖∑ i ∈ range (n + 1 - h), b (i + h) * conj (b i)‖ < δ ^ 2 * (↑(n + 1 : ℕ)) / 4 := by
    apply (eventually_all_finset (Ico 1 H)).mpr
    intro h hmem
    have ht := (hc h (mem_Ico.mp hmem).1).comp (tendsto_sub_atTop_nat h)
    filter_upwards [Metric.tendsto_nhds.mp ht (δ ^ 2 / 4) (by positivity),
      eventually_ge_atTop h] with n hn hnh
    simp only [Function.comp_apply] at hn
    rw [dist_inv_natCast_mul_zero_lt_iff (Nat.succ_pos (n - h))] at hn
    have hindex : n + 1 - h = n - h + 1 := by omega
    rw [hindex]
    exact hn.trans_le (by
      rw [mul_comm (δ ^ 2), mul_div_assoc]
      gcongr
      omega)
  filter_upwards [hsmall, eventually_ge_atTop (4 * H)] with n hn hnH
  rw [dist_inv_natCast_mul_zero_lt_iff (Nat.succ_pos n)]
  by_contra! h
  rw [mul_comm] at h
  have hpos := he.trans_le (weyl_sum_lag_count b (fun i _ ↦ hb i) hd.le
    (by omega : 4 * H ≤ n + 1) h)
  obtain ⟨i, hi⟩ := card_pos.mp (by exact_mod_cast hpos)
  exact (not_le.mpr (hn i (mem_filter.mp hi).1)) (mem_filter.mp hi).2

/-- **Van der Corput's difference test.** The averages of a bounded sequence tend to zero
if its correlation averages tend to zero at every fixed positive lag. -/
theorem tendsto_average_zero_of_tendsto_lag_correlation_average_zero (b : ℕ → 𝕜)
    (hb : ∃ M : ℝ, ∀ n, ‖b n‖ ≤ M)
    (hc : ∀ h : ℕ, 0 < h → Tendsto (fun n : ℕ ↦
      ((↑(n + 1 : ℕ) : 𝕜)⁻¹ * ∑ i ∈ range (n + 1), b (i + h) * conj (b i))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((↑(n + 1 : ℕ) : 𝕜)⁻¹ * ∑ i ∈ range (n + 1), b i)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hb
  let c : ℝ := max 1 M
  have hcpos : 0 < c := zero_lt_one.trans_le (le_max_left ..)
  let a : 𝕜 := (c : 𝕜)
  have han : ‖a‖ = c := by simp [a, abs_of_pos hcpos]
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, norm_zero] at han
    exact hcpos.ne han
  let u (n : ℕ) := a⁻¹ * b n
  have hu (n : ℕ) : ‖u n‖ ≤ 1 := by
    change ‖a⁻¹ * b n‖ ≤ 1
    rw [norm_mul, norm_inv, han, inv_mul_le_iff₀ hcpos, mul_one]
    exact (hM n).trans (le_max_right ..)
  have hcorr (h : ℕ) (hh : 0 < h) : Tendsto (fun n : ℕ ↦
      ((↑(n + 1 : ℕ) : 𝕜)⁻¹ * ∑ i ∈ range (n + 1), u (i + h) * conj (u i))) atTop (𝓝 0) := by
    have H := (hc h hh).const_mul (a⁻¹ * conj (a⁻¹))
    rw [mul_zero] at H
    refine H.congr fun n ↦ ?_
    have he (i : ℕ) : u (i + h) * conj (u i) =
        (a⁻¹ * conj (a⁻¹)) * (b (i + h) * conj (b i)) := by
      simp only [u, map_mul]
      ac_rfl
    simp only [he, ← mul_sum]
    ac_rfl
  have H := (tendsto_average_zero_unit u hu hcorr).const_mul a
  rw [mul_zero] at H
  refine H.congr fun n ↦ ?_
  simp only [u, ← mul_sum]
  calc
    _ = (↑(n + 1 : ℕ) : 𝕜)⁻¹ * ((a * a⁻¹) * ∑ i ∈ range (n + 1), b i) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ ha0, one_mul]

end TauCeti
