/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Defect.RegularVariation
public import TauCeti.Probability.GaltonWatson.Survival.Ratio
import TauCeti.Analysis.SpecificLimits.Averaging
/-!
# Slack's survival estimate
For an offspring law with generating function `f = pgf id ν`, defect `D = ν.pgfDefect` and survival
probabilities `s j = 1 - f^[j] 0`, if `D` is regularly varying at `0` with index `α > 1`, the law is
critical and `j * D (s j) / s j → 1 / (α - 1)`.
The fixed-scale defect limit along a divergent norming sequence is handled by
`Filter.Tendsto.pgfDefect_mul_div_nhdsGT_zero` in `Defect/RegularVariation.lean`.
## References
* R. S. Slack, *A branching process with mean one and possibly infinite variance* (1968);
* I. Kortchemski, *random-trees-lean* and *A simple proof of Duquesne's theorem* (2013). -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
open TauCeti.Probability
namespace TauCeti.Probability
open MeasureTheory.Measure
private theorem intervalIntegral_inv_pgfDefect_bounds {ν : Measure ℕ} [IsProbabilityMeasure ν]
  (hmean : ν.offspringMean ≤ 1) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) (hab : a < b)
  (hlen : b - a = ν.pgfDefect b) : 1 ≤ ∫ u in a..b, (ν.pgfDefect u)⁻¹ ∧ (∫ u in a..b, (ν.pgfDefect
  u)⁻¹) ≤ ν.pgfDefect b / ν.pgfDefect a := by
  have h1 : ν {1} ≠ 1 := by
    intro h1; have hzero := pgfDefect_eq_zero_of_measure_singleton_eq_one h1 b; linarith
  have hle : a ≤ b := hab.le; have hmem_a : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, le_trans hle hb⟩
  have hmem_b : b ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hle, hb⟩
  have hmono := ν.monotoneOn_pgfDefect hmean
  have hDapos : 0 < ν.pgfDefect a := ν.pgfDefect_pos hmean h1 ⟨ha, hmem_a.2⟩
  have hDbpos : 0 < ν.pgfDefect b := ν.pgfDefect_pos hmean h1 ⟨ha.trans hab, hmem_b.2⟩
  have hii : IntervalIntegrable (fun u : ℝ => (ν.pgfDefect u)⁻¹) volume a b :=
    intervalIntegrable_inv_pgfDefect hmean ha hb hle
  have hlow_pt : ∀ u ∈ Icc a b, (ν.pgfDefect b)⁻¹ ≤ (ν.pgfDefect u)⁻¹ := by
    intro u hu; have hmem_u : u ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hu.1, hu.2.trans hb⟩
    have hDupos : 0 < ν.pgfDefect u := ν.pgfDefect_pos hmean h1 ⟨ha.trans_le hu.1, hmem_u.2⟩
    exact inv_anti₀ hDupos (hmono hmem_u hmem_b hu.2)
  have hup_pt : ∀ u ∈ Icc a b, (ν.pgfDefect u)⁻¹ ≤ (ν.pgfDefect a)⁻¹ := by
    intro u hu; have hmem_u : u ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hu.1, hu.2.trans hb⟩
    exact inv_anti₀ hDapos (hmono hmem_a hmem_u hu.1)
  have hlow_int := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (c := (ν.pgfDefect b)⁻¹)) hii hlow_pt
  have hup_int := intervalIntegral.integral_mono_on hle hii
    (intervalIntegrable_const (c := (ν.pgfDefect a)⁻¹)) hup_pt
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow_int hup_int; refine ⟨?_, ?_⟩
  · rw [hlen, mul_inv_cancel₀ hDbpos.ne'] at hlow_int
    exact hlow_int
  · rw [hlen] at hup_int
    rw [div_eq_mul_inv]; exact hup_int
private theorem integral_inv_pgfDefect_increment_bounds {ν : Measure ℕ} [IsProbabilityMeasure ν]
  (hmean : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) {s : ℕ → ℝ} (hs_pos : ∀ j, 0 < s j) (hs_le_one : ∀
  j, s j ≤ 1) (hrec : ∀ j, s (j + 1) = s j - ν.pgfDefect (s j)) (j : ℕ) : 1
  ≤ ∫ u in s (j + 1)..s j, (ν.pgfDefect u)⁻¹ ∧ (∫ u in s (j + 1)..s j, (ν.pgfDefect u)⁻¹) ≤
  ν.pgfDefect (s j) / ν.pgfDefect (s (j + 1)) := by
  have hlen : s j - s (j + 1) = ν.pgfDefect (s j) := by have h := hrec j; linarith
  have hlt : s (j + 1) < s j := by
    have hpos := ν.pgfDefect_pos hmean h1 ⟨hs_pos j, hs_le_one j⟩; linarith
  exact intervalIntegral_inv_pgfDefect_bounds hmean (hs_pos (j + 1)) (hs_le_one j) hlt hlen
private theorem tendsto_integral_inv_pgfDefect_div_natCast {ν : Measure ℕ} [IsProbabilityMeasure ν]
  {α : ℝ} (hα : 1 < α) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) /
  ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun k : ℕ => (∫ u in (1 - (pgf id ν)^[k]
  0)..(1 : ℝ), (ν.pgfDefect u)⁻¹) / (k : ℝ)) atTop (𝓝 1) := by
  -- Stage 1: monotonicity and recurrence of the survival sequence `s j = 1 - f^[j] 0`.
  have hcrit : ν.offspringMean = 1 := offspringMean_eq_one_of_tendsto_pgfDefect_mul_div hα hDvar
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos (by simp [hcrit]) j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    simpa only [s] using one_sub_iterate_pgf_zero_le_one (ν := ν) j
  have hrec (j : ℕ) : s (j + 1) = s j - ν.pgfDefect (s j) := by
    simpa only [s] using one_sub_iterate_pgf_zero_succ ν j
  have hs_next_lt (j : ℕ) : s (j + 1) < s j := by
    have hpos := ν.pgfDefect_pos hcrit.le h1 ⟨hs_pos j, hs_le_one j⟩
    linarith [hrec j]
  have hs_nhds : Tendsto s atTop (𝓝[>] (0 : ℝ)) := by
    simpa only [s] using tendsto_one_sub_iterate_pgf_zero_nhdsGT_zero (by simp [hcrit]) hcrit.le h1
  -- Stage 2: the increments of `F` along the survival sequence lie between `1` and the defect
  -- ratio of consecutive terms.
  let F : ℝ → ℝ := fun r => ∫ u in r..(1 : ℝ), (ν.pgfDefect u)⁻¹
  have hinc_bound (j : ℕ) : 1 ≤ F (s (j + 1)) - F (s j) ∧
      F (s (j + 1)) - F (s j) ≤ ν.pgfDefect (s j) / ν.pgfDefect (s (j + 1)) := by
    have hlt := hs_next_lt j
    have hii1 := intervalIntegrable_inv_pgfDefect hcrit.le (hs_pos (j + 1)) (hs_le_one j) hlt.le
    have hii2 := intervalIntegrable_inv_pgfDefect hcrit.le (hs_pos j)
      (le_refl (1 : ℝ)) (hs_le_one j)
    have hsplit : F (s (j + 1)) - F (s j) = ∫ u in s (j + 1)..s j, (ν.pgfDefect u)⁻¹ := by
      dsimp only [F]; have hadd := intervalIntegral.integral_add_adjacent_intervals hii1 hii2
      linarith
    rw [hsplit]; exact integral_inv_pgfDefect_increment_bounds hcrit.le h1 hs_pos hs_le_one hrec j
  -- Stage 3: the defect ratio tends to `1`, so the increments tend to `1`.
  have hratio_a :
      Tendsto (fun j : ℕ => ν.pgfDefect (s (j + 1)) / ν.pgfDefect (s j)) atTop (𝓝 1) := by
    have hs_ratio : Tendsto (fun j : ℕ => s (j + 1) / s j) atTop (𝓝 1) := by
      have h := tendsto_one_sub_iterate_pgf_zero_succ_div hcrit.le
      rw [hcrit, ENNReal.toReal_one] at h; simpa only [s] using h
    have h := tendsto_pgfDefect_div_of_tendsto_div hcrit.le hDvar hs_nhds hs_ratio one_pos
    simpa only [Real.one_rpow] using h
  have hinc_tendsto : Tendsto (fun j : ℕ => F (s (j + 1)) - F (s j)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun j : ℕ => ν.pgfDefect (s j) / ν.pgfDefect (s (j + 1))) atTop (𝓝 1) := by
      have h := hratio_a.inv₀ (by norm_num : (1 : ℝ) ≠ 0); rw [inv_one] at h
      refine h.congr fun j => ?_; rw [inv_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
      hinv (Eventually.of_forall fun j => (hinc_bound j).1)
      (Eventually.of_forall fun j => (hinc_bound j).2)
  -- Stage 4: averaging the increments gives `F (s k) / k → 1`.
  have hFoverk : Tendsto (fun k : ℕ => F (s k) / (k : ℝ)) atTop (𝓝 1) := by
    have h := TauCeti.tendsto_div_natCast_of_succ_eq_one_sub_div_mul_add
      (u := fun k => F (s k)) (a := fun k => F (s (k + 1)) - F (s k)) (S := fun _ => 0)
      (b := 0) (c := 1) (θ := 0) (by norm_num) hinc_tendsto (by simp)
      (Eventually.of_forall fun k => by ring)
    simpa only [zero_div, add_zero, div_one] using h
  simpa only [s, F] using hFoverk
/-- **Slack's estimate:** let `f = pgf id ν` and `D = ν.pgfDefect`, so
`s j = 1 - f^[j] 0` is the probability that the Galton–Watson process with offspring law `ν` is
alive at generation `j`. If `D` is regularly varying of index `α > 1` at `0`, then
`j * D (s j) / s j → 1 / (α - 1)`. -/
theorem tendsto_natCast_mul_pgfDefect_one_sub_iterate_pgf_zero_div {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ =>
  ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun j : ℕ => (j : ℝ) *
  ν.pgfDefect (1 - (pgf id ν)^[j] 0) / (1 - (pgf id ν)^[j] 0)) atTop (𝓝 (1 / (α - 1))) := by
  have hcrit : ν.offspringMean = 1 := offspringMean_eq_one_of_tendsto_pgfDefect_mul_div hα hDvar
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos (by simp [hcrit]) j
  have hs_nhds : Tendsto s atTop (𝓝[>] (0 : ℝ)) := by
    simpa only [s] using tendsto_one_sub_iterate_pgf_zero_nhdsGT_zero (by simp [hcrit]) hcrit.le h1
  let F : ℝ → ℝ := fun r => ∫ u in r..(1 : ℝ), (ν.pgfDefect u)⁻¹
  have hFk : Tendsto (fun j : ℕ => F (s j) * ((α - 1) * ν.pgfDefect (s j) / s j)) atTop (𝓝 1) :=
    (tendsto_integral_inv_pgfDefect_mul hα hDvar).comp hs_nhds
  have hFoverk : Tendsto (fun k : ℕ => F (s k) / (k : ℝ)) atTop (𝓝 1) := by
    simpa only [s, F] using tendsto_integral_inv_pgfDefect_div_natCast hα hDvar
  have hquot := hFk.div hFoverk one_ne_zero
  have hquot1 : Tendsto (fun k : ℕ => (F (s k) * ((α - 1) * ν.pgfDefect (s k) / s k)) / (F (s k) /
    (k : ℝ))) atTop (𝓝 1) := by
    have h := hquot; rw [div_one] at h
    exact h.congr fun k => by simp only [Pi.div_apply]
  have hkD_aux : Tendsto (fun k : ℕ => (k : ℝ) * (α - 1) * ν.pgfDefect (s k) / s k) atTop
      (𝓝 1) := by
    refine hquot1.congr' ?_; filter_upwards [eventually_gt_atTop 0,
      hFoverk.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)] with k hk hFratio
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hk)
    have hFne : F (s k) ≠ 0 := (div_ne_zero_iff.mp hFratio).1
    have hskne : s k ≠ 0 := (hs_pos k).ne'; field_simp [hkR, hFne, hskne]
  have hmul := hkD_aux.const_mul ((α - 1)⁻¹); have hval : (α - 1)⁻¹ * 1 = (α - 1)⁻¹ := mul_one _
  rw [hval] at hmul
  have hfinal : Tendsto (fun j : ℕ => (j : ℝ) * ν.pgfDefect (s j) / s j) atTop (𝓝 ((α - 1)⁻¹)) := by
    refine hmul.congr' ?_; filter_upwards with k
    have hαne : (α - 1) ≠ 0 := by linarith
    have hskne : s k ≠ 0 := (hs_pos k).ne'; field_simp [hαne, hskne]
  simpa only [s, one_div] using hfinal
end TauCeti.Probability
