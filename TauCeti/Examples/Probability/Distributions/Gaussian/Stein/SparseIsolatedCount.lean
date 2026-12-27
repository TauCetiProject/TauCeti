/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.SparseIsolatedCount
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds

/-!
# The normal approximation of isolated vertices at `p = n ^ (-3/2)`

At the edge probability `p = n ^ (-3/2)` the bound
`TauCeti.Probability.isolatedCountNormalBound n p` on the distance of the standardized number of
isolated vertices of `G(n, p)` from the standard normal law is `0.458`, `0.143` and `0.0452` for
`n = 10³`, `10⁵` and `10⁷`. For comparison, the asymptotic value
`(√2 + 2 / √π) / (n √p) = (√2 + 2 / √π) n ^ (-1/4)` of
`TauCeti.Probability.isEquivalent_isolatedCountNormalBound` rounds to `0.452`, `0.143` and
`0.0452`.
-/

public section

open Real TauCeti.Probability

namespace TauCeti.Examples.SteinSparseIsolatedCount

/-- An enclosure of `(1 - p) ^ m` by Taylor polynomials, for `y₀ ≤ m p`, `p ≤ p₁` and
`m p₁ / (1 - p₁) ≤ y₁`. -/
private theorem one_sub_pow_mem_Icc {m : ℕ} {p p₁ y₀ y₁ : ℝ} (hp₀ : 0 < p) (hp : p ≤ p₁)
    (hp₁ : p₁ < 1) (hy₀ : 0 ≤ y₀) (hy : y₀ ≤ m * p) (hy₁ : m * (p₁ / (1 - p₁)) ≤ y₁)
    (hy₁' : y₁ ≤ 1) :
    (1 - p) ^ m ∈ Set.Icc (1 - y₁ + y₁ ^ 2 / 2 - y₁ ^ 3 / 6 - y₁ ^ 4 * (5 / 96))
      (1 - y₀ + y₀ ^ 2 / 2 - y₀ ^ 3 / 6 + y₀ ^ 4 * (5 / 96)) := by
  have hr : 0 < 1 - p₁ := sub_pos.2 hp₁
  have hy₀₁ : m * p ≤ y₁ := by
    refine le_trans ?_ hy₁
    gcongr
    exact hp.trans (le_div_self (hp₀.le.trans hp) hr (by linarith))
  have hp₁₀ : 0 ≤ p₁ := hp₀.le.trans hp
  have taylor {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ 1) := abs_le.1 (Real.exp_bound (x := -y)
    (by rwa [abs_neg, abs_of_nonneg h₀]) (n := 4) (by norm_num))
  constructor
  · have h := (taylor (hy₀.trans (hy.trans hy₀₁)) hy₁').1
    have hexp : exp (-y₁) ≤ (1 - p) ^ m := by
      refine le_trans ?_ (exp_neg_mul_div_one_sub_le_one_sub_pow (hp.trans_lt hp₁) m)
      gcongr
      exact le_trans (by gcongr) hy₁
    rw [abs_neg, abs_of_nonneg (hy₀.trans (hy.trans hy₀₁))] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · have h := (taylor hy₀ (hy.trans (hy₀₁.trans hy₁'))).2
    have hexp : (1 - p) ^ m ≤ exp (-y₀) := by
      refine (pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p) m).trans ?_
      rw [← exp_natCast_mul]
      gcongr
      linarith
    rw [abs_neg, abs_of_nonneg hy₀] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

section Enclosure

variable {n p p₀ p₁ a a₀ a₁ : ℝ}

/-- An enclosure of the factor `k` of `isolatedCountNormalBound_eq_div`. -/
private theorem k_mem_Icc (hn : 0 < n) (hp₀ : 0 < p₀) (hp : p ∈ Set.Icc p₀ p₁)
    (ha : a ∈ Set.Icc a₀ a₁) (ha₁ : a₁ ≤ 1) :
    (1 - a) / (n * p) + a ∈
      Set.Icc ((1 - a₁) / (n * p₁) + a₀) ((1 - a₀) / (n * p₀) + a₁) := by
  obtain ⟨hp, hp'⟩ := hp
  obtain ⟨ha, ha'⟩ := ha
  have : 0 < p := hp₀.trans_le hp
  have : 0 ≤ 1 - a₁ := sub_nonneg.2 ha₁
  have : 0 ≤ 1 - a := by linarith
  have : 0 ≤ 1 - a₀ := by linarith
  constructor <;> gcongr

/-- An enclosure of the factor `v` of `isolatedCountNormalBound_eq_div`. -/
private theorem v_mem_Icc (hn : 1 ≤ n) (hp₀ : 0 < p₀) (hp : p ∈ Set.Icc p₀ p₁) (hp₁ : p₁ < 1)
    (ha : a ∈ Set.Icc a₀ a₁) (ha₀ : 0 < a₀) (ha₁ : a₁ ≤ 1) (hd : n * p₁ ≤ 1 / 2)
    (hd₀ : p₁ ≤ n * p₀) :
    a * (1 - 1 / n) * (1 - n * p * a * (1 - 1 / n)) +
        (1 - 1 / n) * a ^ 2 / (1 - p) * (1 + 2 * p - 2 * (n * p) + (n * p - p) ^ 2) ∈
      Set.Icc
        (a₀ * (1 - 1 / n) * (1 - n * p₁ * a₁ * (1 - 1 / n)) +
          (1 - 1 / n) * a₀ ^ 2 / (1 - p₀) * (1 + 2 * p₀ - 2 * (n * p₁) + (n * p₀ - p₁) ^ 2))
        (a₁ * (1 - 1 / n) * (1 - n * p₀ * a₀ * (1 - 1 / n)) +
          (1 - 1 / n) * a₁ ^ 2 / (1 - p₁) * (1 + 2 * p₁ - 2 * (n * p₀) + (n * p₁ - p₀) ^ 2)) := by
  obtain ⟨hp, hp'⟩ := hp
  obtain ⟨ha, ha'⟩ := ha
  have hp_pos : 0 < p := hp₀.trans_le hp
  have hp₁_pos : 0 < p₁ := hp_pos.trans_le hp'
  have ha_pos : 0 < a := ha₀.trans_le ha
  have ha₁_pos : 0 < a₁ := ha_pos.trans_le ha'
  have ht₀ : 0 ≤ 1 - 1 / n := sub_nonneg.2 ((div_le_one (by linarith)).2 hn)
  have ht₁ : 1 - 1 / n ≤ 1 := sub_le_self 1 (by positivity)
  have : 0 < 1 - p₁ := sub_pos.2 hp₁
  have : 0 < 1 - p := by linarith
  have : 0 < n := by linarith
  have hone : n * p₁ * a₁ * (1 - 1 / n) ≤ 1 := by
    have : n * p₁ * a₁ * (1 - 1 / n) ≤ 1 / 2 * 1 * 1 := by gcongr
    linarith
  have hnp : n * p ≤ n * p₁ := by gcongr
  have hnp₀ : n * p₀ ≤ n * p := by gcongr
  have h₁ : 0 ≤ 1 - n * p₁ * a₁ * (1 - 1 / n) := sub_nonneg.2 hone
  have h₂ : 0 ≤ 1 - n * p * a * (1 - 1 / n) := by
    refine h₁.trans ?_
    gcongr
  have h₃ : 0 ≤ 1 + 2 * p₀ - 2 * (n * p₁) + (n * p₀ - p₁) ^ 2 := by
    nlinarith [sq_nonneg (n * p₀ - p₁)]
  have h₄ : 0 ≤ 1 + 2 * p - 2 * (n * p) + (n * p - p) ^ 2 := by
    nlinarith [sq_nonneg (n * p - p)]
  have : 0 ≤ n * p₀ - p₁ := sub_nonneg.2 hd₀
  have h₆ : 0 ≤ n * p - p := by linarith
  constructor <;> gcongr

/-- An enclosure of the factor `e` of `isolatedCountNormalBound_eq_div`. -/
private theorem e_mem_Icc (hn : 2 ≤ n) (hp₀ : 0 < p₀) (hp : p ∈ Set.Icc p₀ p₁) (hp₁ : p₁ < 1)
    (ha : a ∈ Set.Icc a₀ a₁) (ha₀ : 0 < a₀) (ha₁ : a₁ ≤ 1) :
    3 * a * (1 - 1 / n) + n * p * (1 - 1 / n) * (1 - 2 / n) * a ^ 2 / (1 - p) +
        (1 - a) / (n * p) + a / n ∈
      Set.Icc
        (3 * a₀ * (1 - 1 / n) + n * p₀ * (1 - 1 / n) * (1 - 2 / n) * a₀ ^ 2 / (1 - p₀) +
          (1 - a₁) / (n * p₁) + a₀ / n)
        (3 * a₁ * (1 - 1 / n) + n * p₁ * (1 - 1 / n) * (1 - 2 / n) * a₁ ^ 2 / (1 - p₁) +
          (1 - a₀) / (n * p₀) + a₁ / n) := by
  obtain ⟨hp, hp'⟩ := hp
  obtain ⟨ha, ha'⟩ := ha
  have hn₀ : 0 < n := by linarith
  have hp_pos : 0 < p := hp₀.trans_le hp
  have hp₁_pos : 0 < p₁ := hp_pos.trans_le hp'
  have ha_pos : 0 < a := ha₀.trans_le ha
  have ha₁_pos : 0 < a₁ := ha_pos.trans_le ha'
  have : 0 ≤ 1 - 1 / n := sub_nonneg.2 ((div_le_one hn₀).2 (by linarith))
  have : 0 ≤ 1 - 2 / n := sub_nonneg.2 ((div_le_one hn₀).2 hn)
  have : 0 < 1 - p₁ := sub_pos.2 hp₁
  have : 0 < 1 - p := by linarith
  have : 0 ≤ 1 - a₁ := sub_nonneg.2 ha₁
  have : 0 ≤ 1 - a := by linarith
  have : 0 ≤ 1 - a₀ := by linarith
  constructor <;> gcongr

/-- An enclosure of the factored form of `isolatedCountNormalBound_eq_div` from enclosures of its
parts. -/
private theorem abs_factored_sub_lt {c ε k k₀ k₁ z z₀ z₁ q q₀ q₁ e e₀ e₁ w w₀ w₁ : ℝ}
    (hk₀ : 0 < k₀) (hk : k ∈ Set.Icc k₀ k₁) (hz₀ : 0 ≤ z₀) (hz : z ∈ Set.Icc z₀ z₁)
    (hq₀ : 0 < q₀) (hq : q ∈ Set.Icc q₀ q₁) (he₀ : 0 ≤ e₀) (he : e ∈ Set.Icc e₀ e₁)
    (hw₀ : 0 < w₀) (hw : w ∈ Set.Icc w₀ w₁)
    (hlow : c - ε < (0.797884 * z₀ / k₁ + e₀ / (k₁ * q₁)) / w₁)
    (hup : (0.797885 * z₁ / k₀ + e₁ / (k₀ * q₀)) / w₀ < c + ε) :
    |(√(2 / π) * z / k + e / (k * q)) / w - c| < ε := by
  obtain ⟨hk, hk'⟩ := hk
  obtain ⟨hz, hz'⟩ := hz
  obtain ⟨hq, hq'⟩ := hq
  obtain ⟨he, he'⟩ := he
  obtain ⟨hw, hw'⟩ := hw
  have hk_pos : 0 < k := hk₀.trans_le hk
  have : 0 < k₁ := hk_pos.trans_le hk'
  have : 0 < q := hq₀.trans_le hq
  have he_pos : 0 ≤ e := he₀.trans he
  have : 0 ≤ e₁ := he_pos.trans he'
  have hz_pos : 0 ≤ z := hz₀.trans hz
  have : 0 ≤ z₁ := hz_pos.trans hz'
  have : 0 < w := hw₀.trans_le hw
  rw [abs_sub_lt_iff]
  constructor
  · refine sub_lt_iff_lt_add'.2 (lt_of_le_of_lt ?_ hup)
    gcongr
    exact sqrt_two_div_pi_lt_d6.le
  · refine sub_lt_comm.1 (hlow.trans_le ?_)
    gcongr
    exact sqrt_two_div_pi_gt_d6.le

end Enclosure

/-- An enclosure of `isolatedCountNormalBound n p` from enclosures of the factors in
`isolatedCountNormalBound_eq_div`. The numbers `z₀, z₁` and `q₀, q₁` enclose the two square roots
there, and `w₀, w₁` enclose `n √p`. -/
private theorem abs_isolatedCountNormalBound_sub_lt {n : ℕ}
    {p c ε p₀ p₁ a₀ a₁ k₀ k₁ v₀ v₁ e₀ e₁ z₀ z₁ q₀ q₁ w₀ w₁ : ℝ} (hn : 3 ≤ n) (hp₀ : 0 < p₀)
    (hp : p ∈ Set.Icc p₀ p₁) (hp₁ : p₁ < 1) (hd : n * p₁ ≤ 1 / 2) (hd₀ : p₁ ≤ n * p₀)
    (ha₀ : 0 < a₀) (ha : (1 - p) ^ (n - 2) ∈ Set.Icc a₀ a₁) (ha₁ : a₁ ≤ 1)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ (1 - a₁) / (n * p₁) + a₀) (hk' : (1 - a₀) / (n * p₀) + a₁ ≤ k₁)
    (hv : v₀ ≤ a₀ * (1 - 1 / n) * (1 - n * p₁ * a₁ * (1 - 1 / n)) +
      (1 - 1 / n) * a₀ ^ 2 / (1 - p₀) * (1 + 2 * p₀ - 2 * (n * p₁) + (n * p₀ - p₁) ^ 2))
    (hv' : a₁ * (1 - 1 / n) * (1 - n * p₀ * a₀ * (1 - 1 / n)) +
      (1 - 1 / n) * a₁ ^ 2 / (1 - p₁) * (1 + 2 * p₁ - 2 * (n * p₀) + (n * p₁ - p₀) ^ 2) ≤ v₁)
    (he₀ : 0 ≤ e₀) (he : e₀ ≤ 3 * a₀ * (1 - 1 / n) + n * p₀ * (1 - 1 / n) * (1 - 2 / n) *
      a₀ ^ 2 / (1 - p₀) + (1 - a₁) / (n * p₁) + a₀ / n)
    (he' : 3 * a₁ * (1 - 1 / n) + n * p₁ * (1 - 1 / n) * (1 - 2 / n) * a₁ ^ 2 / (1 - p₁) +
      (1 - a₀) / (n * p₀) + a₁ / n ≤ e₁)
    (hz₀ : 0 ≤ z₀) (hz : z₀ ^ 2 ≤ 2 * (v₀ + (1 - p₁) * a₀ * k₀))
    (hz₁ : 0 ≤ z₁) (hz' : 2 * (v₁ + a₁ * k₁) ≤ z₁ ^ 2)
    (hq₀ : 0 < q₀) (hq : q₀ ^ 2 ≤ (1 - p₁) * a₀ * k₀) (hq₁ : 0 ≤ q₁) (hq' : a₁ * k₁ ≤ q₁ ^ 2)
    (hw₀ : 0 < w₀) (hw : n * √p ∈ Set.Icc w₀ w₁)
    (hlow : c - ε < (0.797884 * z₀ / k₁ + e₀ / (k₁ * q₁)) / w₁)
    (hup : (0.797885 * z₁ / k₀ + e₁ / (k₀ * q₀)) / w₀ < c + ε) :
    |isolatedCountNormalBound n p - c| < ε := by
  have hp_pos : 0 < p := hp₀.trans_le hp.1
  have hn₂ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hkm := k_mem_Icc (n := (n : ℝ)) (by linarith) hp₀ hp ha ha₁
  have hvm := v_mem_Icc (n := (n : ℝ)) (by linarith) hp₀ hp hp₁ ha ha₀ ha₁ hd hd₀
  have hem := e_mem_Icc (n := (n : ℝ)) (by linarith) hp₀ hp hp₁ ha ha₀ ha₁
  rw [isolatedCountNormalBound_eq_div hn hp_pos (hp.2.trans_lt hp₁)]
  generalize (1 - p) ^ (n - 2) = a at *
  generalize (1 - a) / (n * p) + a = k at *
  generalize a * (1 - 1 / (n : ℝ)) * (1 - n * p * a * (1 - 1 / n)) +
    (1 - 1 / n) * a ^ 2 / (1 - p) * (1 + 2 * p - 2 * (n * p) + (n * p - p) ^ 2) = v at *
  generalize 3 * a * (1 - 1 / (n : ℝ)) + n * p * (1 - 1 / n) * (1 - 2 / n) * a ^ 2 / (1 - p) +
    (1 - a) / (n * p) + a / n = e at *
  have hk₀' : k₀ ≤ k := hk.trans hkm.1
  have hk₁' : k ≤ k₁ := hkm.2.trans hk'
  have hr : 0 < 1 - p₁ := sub_pos.2 hp₁
  have ha_pos : 0 < a := ha₀.trans_le ha.1
  have hr' : 0 < 1 - p := hr.trans_le (by linarith [hp.2])
  have hb₀ : (1 - p₁) * a₀ * k₀ ≤ (1 - p) * a * k := by
    gcongr
    exacts [hp.2, ha.1]
  have hb₁ : (1 - p) * a * k ≤ a₁ * k₁ := by
    have h₁ : (1 - p) * a ≤ a₁ :=
      (mul_le_of_le_one_left ha_pos.le (by linarith)).trans ha.2
    exact mul_le_mul h₁ hk₁' (hk₀.le.trans hk₀') (ha_pos.le.trans ha.2)
  have hzl : z₀ ≤ √(2 * (v + (1 - p) * a * k)) := Real.le_sqrt_of_sq_le (by linarith [hvm.1])
  have hzu : √(2 * (v + (1 - p) * a * k)) ≤ z₁ :=
    Real.sqrt_le_iff.2 ⟨hz₁, by linarith [hvm.2]⟩
  have hql : q₀ ≤ √((1 - p) * a * k) := Real.le_sqrt_of_sq_le (hq.trans hb₀)
  have hqu : √((1 - p) * a * k) ≤ q₁ := Real.sqrt_le_iff.2 ⟨hq₁, hb₁.trans hq'⟩
  exact abs_factored_sub_lt hk₀ ⟨hk₀', hk₁'⟩ hz₀ ⟨hzl, hzu⟩ hq₀ ⟨hql, hqu⟩ he₀
    ⟨he.trans hem.1, hem.2.trans he'⟩ hw₀ hw hlow hup

/-- For `p = n ^ (-3/2)`, enclosures of `p` and of `n √p = n ^ (1/4)` by checking powers. -/
private theorem rpow_mem_Icc {n p₀ p₁ w₀ w₁ : ℝ} (hn : 0 < n) (hp₁ : 0 ≤ p₁) (hw₁ : 0 ≤ w₁)
    (hp : p₀ ^ 2 * n ^ 3 ≤ 1) (hp' : 1 ≤ p₁ ^ 2 * n ^ 3) (hw : w₀ ^ 4 ≤ n) (hw' : n ≤ w₁ ^ 4) :
    n ^ (-(3 / 2) : ℝ) ∈ Set.Icc p₀ p₁ ∧ n * √(n ^ (-(3 / 2) : ℝ)) ∈ Set.Icc w₀ w₁ := by
  have hpos : 0 < n ^ (-(3 / 2) : ℝ) := rpow_pos_of_pos hn _
  have h₁ : (n ^ (-(3 / 2) : ℝ)) ^ 2 * n ^ 3 = 1 := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hn.le, ← rpow_add hn]
    norm_num
  have h₂ : (n * √(n ^ (-(3 / 2) : ℝ))) ^ 4 = n := by
    rw [mul_pow, show 4 = 2 * 2 by rfl, pow_mul √_, Real.sq_sqrt hpos.le]
    linear_combination n * h₁
  have hn₃ : 0 < n ^ 3 := by positivity
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_of_sq_le_sq (le_of_mul_le_mul_right (hp.trans_eq h₁.symm) hn₃) hpos.le
  · exact le_of_sq_le_sq (le_of_mul_le_mul_right (h₁.trans_le hp') hn₃) hp₁
  · exact le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (hw.trans_eq h₂.symm)
  · exact le_of_pow_le_pow_left₀ four_ne_zero hw₁ (h₂.trans_le hw')

/-- At `n = 10³` and `p = n ^ (-3/2)` the bound is `0.458`, to three significant digits. -/
theorem abs_isolatedCountNormalBound_ten_pow_three_sub_lt :
    |isolatedCountNormalBound (10 ^ 3) ((10 ^ 3 : ℝ) ^ (-(3 / 2) : ℝ)) - 0.458| < 5e-4 := by
  obtain ⟨hp, hw⟩ := rpow_mem_Icc (n := 10 ^ 3) (p₀ := 0.000031622776)
    (p₁ := 0.000031622777) (w₀ := 5.623413) (w₁ := 5.623414) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  generalize (10 ^ 3 : ℝ) ^ (-(3 / 2) : ℝ) = p at *
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have ha := one_sub_pow_mem_Icc (m := 10 ^ 3 - 2) (y₀ := 0.03155953)
    (y₁ := 0.03156053) hp_pos hp.2 (by norm_num) (by norm_num)
    (by norm_num; linarith [hp.1]) (by norm_num) (by norm_num)
  replace ha := Set.Icc_subset_Icc (a₂ := 0.9689322) (b₂ := 0.9689333) (by norm_num)
    (by norm_num) ha
  replace hw : ((10 ^ 3 : ℕ) : ℝ) * √p ∈ Set.Icc 5.623413 5.623414 := by exact_mod_cast hw
  refine abs_isolatedCountNormalBound_sub_lt (k₀ := 1.951347) (k₁ := 1.951384)
    (v₀ := 1.81793) (v₁ := 1.817934) (e₀ := 3.916874) (e₁ := 3.916913)
    (z₀ := 2.723451) (z₁ := 2.723489) (q₀ := 1.375013) (q₁ := 1.37505)
    ?_ ?_ hp ?_ ?_ ?_ ?_ ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hw ?_ ?_ <;> norm_num

/-- At `n = 10⁵` and `p = n ^ (-3/2)` the bound is `0.143`, to three significant digits. -/
theorem abs_isolatedCountNormalBound_ten_pow_five_sub_lt :
    |isolatedCountNormalBound (10 ^ 5) ((10 ^ 5 : ℝ) ^ (-(3 / 2) : ℝ)) - 0.143| < 5e-4 := by
  obtain ⟨hp, hw⟩ := rpow_mem_Icc (n := 10 ^ 5) (p₀ := 0.000000031622776)
    (p₁ := 0.000000031622777) (w₀ := 17.782794) (w₁ := 17.782795) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  generalize (10 ^ 5 : ℝ) ^ (-(3 / 2) : ℝ) = p at *
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have ha := one_sub_pow_mem_Icc (m := 10 ^ 5 - 2) (y₀ := 0.00316221435)
    (y₁ := 0.00316221456) hp_pos hp.2 (by norm_num) (by norm_num)
    (by norm_num; linarith [hp.1]) (by norm_num) (by norm_num)
  replace ha := Set.Icc_subset_Icc (a₂ := 0.996842779) (b₂ := 0.996842781) (by norm_num)
    (by norm_num) ha
  replace hw : ((10 ^ 5 : ℕ) : ℝ) * √p ∈ Set.Icc 17.782794 17.782795 := by exact_mod_cast hw
  refine abs_isolatedCountNormalBound_sub_lt (k₀ := 1.995243) (k₁ := 1.995244)
    (v₀ := 1.981101) (v₁ := 1.981102) (e₀ := 3.99205) (e₁ := 3.992052)
    (z₀ := 2.817816) (z₁ := 2.817818) (q₀ := 1.410299) (q₁ := 1.4103)
    ?_ ?_ hp ?_ ?_ ?_ ?_ ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hw ?_ ?_ <;> norm_num

/-- At `n = 10⁷` and `p = n ^ (-3/2)` the bound is `0.0452`, to three significant digits. -/
theorem abs_isolatedCountNormalBound_ten_pow_seven_sub_lt :
    |isolatedCountNormalBound (10 ^ 7) ((10 ^ 7 : ℝ) ^ (-(3 / 2) : ℝ)) - 0.0452| < 5e-5 := by
  obtain ⟨hp, hw⟩ := rpow_mem_Icc (n := 10 ^ 7) (p₀ := 0.000000000031622776)
    (p₁ := 0.000000000031622777) (w₀ := 56.234132) (w₁ := 56.234133) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  generalize (10 ^ 7 : ℝ) ^ (-(3 / 2) : ℝ) = p at *
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have ha := one_sub_pow_mem_Icc (m := 10 ^ 7 - 2) (y₀ := 0.000316227696)
    (y₁ := 0.000316227707) hp_pos hp.2 (by norm_num) (by norm_num)
    (by norm_num; linarith [hp.1]) (by norm_num) (by norm_num)
  replace ha := Set.Icc_subset_Icc (a₂ := 0.9996838222) (b₂ := 0.9996838223) (by norm_num)
    (by norm_num) ha
  replace hw : ((10 ^ 7 : ℕ) : ℝ) * √p ∈ Set.Icc 56.234132 56.234133 := by exact_mod_cast hw
  refine abs_isolatedCountNormalBound_sub_lt (k₀ := 1.999525) (k₁ := 1.999526)
    (v₀ := 1.998103) (v₁ := 1.998104) (e₀ := 3.999208) (e₁ := 3.99921)
    (z₀ := 2.827364) (z₁ := 2.827366) (q₀ := 1.413822) (q₁ := 1.413823)
    ?_ ?_ hp ?_ ?_ ?_ ?_ ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hw ?_ ?_ <;> norm_num

end TauCeti.Examples.SteinSparseIsolatedCount
