/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Defect.Stable
public import TauCeti.Probability.GaltonWatson.Survival.Slack
public import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
/-!
# Extinction at the stable scale
Let `ν` be an offspring law with generating function `f = pgf id ν`; the probability that the
Galton–Watson process with offspring law `ν` is alive at generation `j` is `1 - f^[j] 0`. For an
offspring law whose Łukasiewicz walk has the spectrally positive `α`-stable limit with Laplace
exponent `λ ^ α` (`1 < α < 2`) along a norming `B`, at time scale `k n ∼ δ n / B n` with `δ > 0`,
`B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`; criticality follows from the limit
hypotheses, and the time-scale limit forces eventual positivity of `B`.
## References
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281, Société Mathématique de France, 2002, Theorem 2.3.2;
* R. S. Slack, *A branching process with mean one and possibly infinite variance* (1968);
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees* (2013);
* I. Kortchemski, *random-trees-lean* (the Lean formalization). -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace MeasureTheory.Measure
private noncomputable def pgfDefectRatioInv (ν : Measure ℕ) (t : ℝ) : ℝ :=
  ν.pgfDefect ((max 1 t)⁻¹) / (max 1 t)⁻¹
private theorem pgfDefectRatioInv_eq_of_one_le {ν : Measure ℕ} {t : ℝ} (ht : 1 ≤ t) :
    pgfDefectRatioInv ν t = t * ν.pgfDefect t⁻¹ := by
  unfold pgfDefectRatioInv; rw [max_eq_right ht, div_inv_eq_mul, mul_comm]
private theorem pgfDefectRatioInv_antitone {ν : Measure ℕ} [IsProbabilityMeasure ν] :
    Antitone (pgfDefectRatioInv ν) := by
  intro a b hab; have hmax : max 1 a ≤ max 1 b := max_le_max le_rfl hab
  have hmem (x : ℝ) : (max 1 x)⁻¹ ∈ Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)), inv_le_one_of_one_le₀ (le_max_left _ _)⟩
  have hinv_le : (max 1 b)⁻¹ ≤ (max 1 a)⁻¹ :=
    inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
  have h := MeasureTheory.Measure.monotoneOn_pgfDefect_div ν (hmem b) (hmem a) hinv_le
  simpa only [pgfDefectRatioInv] using h
end MeasureTheory.Measure
namespace TauCeti.Probability
open MeasureTheory.Measure
private theorem isRegularlyVarying_pgfDefectRatioInv {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : IsRegularlyVarying (1 - α) (pgfDefectRatioInv ν) := by
  have hD := isRegularlyVarying_pgfDefect_inv hmean hDvar
  have hmul : IsRegularlyVarying (1 - α) (fun t : ℝ => t * ν.pgfDefect t⁻¹) := by
    have h := (isRegularlyVarying_rpow (1 : ℝ)).mul hD
    simpa only [Real.rpow_one, sub_eq_add_neg] using h
  refine hmul.congr ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact (pgfDefectRatioInv_eq_of_one_le ht).symm
private theorem pgfDefectRatioInv_div_eq {ν : Measure ℕ} {n B sn : ℝ} (hBn : 1 ≤ B) (hsn : 1 ≤ sn⁻¹)
    (hn : n ≠ 0) : ((n * ν.pgfDefect (1 / B)) / ((n * ν.pgfDefect sn) / (B * sn))) =
      pgfDefectRatioInv ν B / pgfDefectRatioInv ν sn⁻¹ := by
  have hBnpos : 0 < B := lt_of_lt_of_le zero_lt_one hBn
  have hsnpos : 0 < sn := inv_pos.mp (lt_of_lt_of_le zero_lt_one hsn)
  rw [pgfDefectRatioInv_eq_of_one_le (ν := ν) hBn, pgfDefectRatioInv_eq_of_one_le (ν := ν) hsn]
  field_simp [hBnpos.ne', hsnpos.ne', hn]
private theorem tendsto_atTop_of_tendsto_mul_div_natCast {k : ℕ → ℕ} {B : ℕ → ℝ} {δ : ℝ}
  (hδ : 0 < δ) (hndivB : Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop)
  (hk : Tendsto (fun n : ℕ => (k n : ℝ) * B n / n) atTop (𝓝 δ)) :
    Tendsto k atTop atTop := by
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := by
    filter_upwards [hndivB.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    exact (div_pos_iff_of_pos_left (Nat.cast_pos.mpr hn0)).1 hn
  have hdiv : Tendsto (fun n : ℕ => (k n : ℝ) / (δ * ((n : ℝ) / B n))) atTop (𝓝 1) := by
    have h := hk.div_const δ; rw [div_self hδ.ne'] at h
    refine h.congr' ?_; filter_upwards [hB, eventually_gt_atTop (0 : ℕ)] with n hBn hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    field_simp [hBn.ne', hnR, hδ.ne']
  exact (tendsto_natCast_atTop_iff (R := ℝ)).1
    ((tendsto_atTop_iff_of_tendsto_div_nhds_one hdiv).2 (hndivB.const_mul_atTop hδ))
private theorem tendsto_natCast_mul_pgfDefect_iterate_div {ν : Measure ℕ} [IsProbabilityMeasure ν]
  {α : ℝ} {B : ℕ → ℝ} {δ : ℝ} {k : ℕ → ℕ} (hα : 1 < α) (hδ : 0 < δ) (hDvar : ∀ c : ℝ, 0 < c →
  Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) (hk_tendsto
  : Tendsto k atTop atTop) (hk : Tendsto (fun n : ℕ => (k n : ℝ) * B n / n) atTop (𝓝 δ)) : Tendsto
  (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 - (pgf id ν)^[k n] 0) / (B n * (1 - (pgf id ν)^[k n] 0)))
  atTop (𝓝 (1 / ((α - 1) * δ))) := by
  have hcrit := offspringMean_eq_one_of_tendsto_pgfDefect_mul_div hα hDvar
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos (by simp [hcrit]) j
  have hnkB : Tendsto (fun n : ℕ => (n : ℝ) / ((k n : ℝ) * B n)) atTop (𝓝 δ⁻¹) := by
    simpa only [inv_div] using hk.inv₀ hδ.ne'
  have hiter_k : Tendsto (fun n : ℕ => (k n : ℝ) * ν.pgfDefect (s (k n)) / s (k n)) atTop
      (𝓝 (1 / (α - 1))) := by
    simpa only [Function.comp_def, s] using
      (tendsto_natCast_mul_pgfDefect_one_sub_iterate_pgf_zero_div hα hDvar).comp hk_tendsto
  have hRel : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (s (k n)) / (B n * s (k n))) atTop
      (𝓝 (1 / ((α - 1) * δ))) := by
    have hprod := hiter_k.mul hnkB
    have hlimval : (1 / (α - 1)) * δ⁻¹ = 1 / ((α - 1) * δ) := by
      have hαne : (α - 1) ≠ 0 := by linarith
      field_simp [hαne, hδ.ne']
    rw [hlimval] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk.eventually_ne hδ.ne'] with n hn hkne
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    have hprod_ne : (k n : ℝ) * B n ≠ 0 := by intro h0; exact hkne (by rw [h0, zero_div])
    have hknR : (k n : ℝ) ≠ 0 := (mul_ne_zero_iff.mp hprod_ne).1
    have hBn : B n ≠ 0 := (mul_ne_zero_iff.mp hprod_ne).2
    have hsk := (hs_pos (k n)).ne'; dsimp only [s]; field_simp [hnR, hknR, hsk, hBn]
  simpa only [s] using hRel
private theorem tendsto_pgfDefectRatioInv_div_iterate {ν : Measure ℕ} {α : ℝ} {B : ℕ → ℝ} {δ : ℝ} {k
  : ℕ → ℕ} {s : ℕ → ℝ} (hα : 1 < α) (hBtop : Tendsto B atTop atTop) (hδ : 0 < δ) (hDlim : ∀ y > 0,
  Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) (hRel : Tendsto (fun n :
  ℕ => (n : ℝ) * ν.pgfDefect (s (k n)) / (B n * s (k n))) atTop (𝓝 (1 / ((α - 1) * δ)))) (hs_pos : ∀
  j : ℕ, 0 < s j) (hs_le_one : ∀ j : ℕ, s j ≤ 1) : Tendsto (fun n : ℕ => pgfDefectRatioInv ν (B n) /
  pgfDefectRatioInv ν ((s (k n))⁻¹)) atTop (𝓝 ((α - 1) * δ)) := by
  have hαmpos : 0 < α - 1 := by linarith [hα]
  have hApos : 0 < (α - 1) * δ := mul_pos hαmpos hδ
  have hD1 : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 / B n)) atTop (𝓝 1) := by
    simpa using hDlim 1 one_pos
  have hB1 : ∀ᶠ n : ℕ in atTop, 1 ≤ B n := hBtop.eventually (eventually_ge_atTop 1)
  have hsn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (s (k n))⁻¹ := by
    filter_upwards with n; exact (one_le_inv₀ (hs_pos (k n))).2 (hs_le_one (k n))
  have hEq_event : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * ν.pgfDefect (1 / B n)) / ((n : ℝ) * ν.pgfDefect (s (k n)) / (B n * s (k n))) =
        pgfDefectRatioInv ν (B n) / pgfDefectRatioInv ν ((s (k n))⁻¹) := by
    filter_upwards [hB1, hsn1, eventually_gt_atTop (0 : ℕ)] with n hBn1 hsn1 hn
    exact pgfDefectRatioInv_div_eq hBn1 hsn1 (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn))
  have hlim := hD1.div hRel (one_div_ne_zero hApos.ne')
  have hlimval : 1 / (1 / ((α - 1) * δ)) = (α - 1) * δ := by field_simp [hApos.ne']
  exact (hlimval ▸ hlim).congr' hEq_event
private theorem tendsto_mul_one_sub_iterate_pgf_zero {ν : Measure ℕ} [IsProbabilityMeasure ν] {α :
  ℝ} {B : ℕ → ℝ} {δ : ℝ} {k : ℕ → ℕ} (hα : 1 < α) (hBtop : Tendsto B atTop atTop) (hδ : 0 < δ)
  (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^
  α))) (hk : Tendsto (fun n : ℕ => (k n : ℝ) * B n / n) atTop
  (𝓝 δ)) : Tendsto (fun n : ℕ => B n * (1 - (pgf id ν)^[k n] 0)) atTop (𝓝 (((α - 1) *
  δ) ^ (-1 / (α - 1)))) := by
  -- Stage 1: consequences of convergence in distribution for the defect.
  have hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0
    : ℝ)) (𝓝 (c ^ α)) := fun c hc => hBtop.pgfDefect_mul_div_nhdsGT_zero hDlim hc
  have hcrit := offspringMean_eq_one_of_tendsto_pgfDefect_mul_div hα hDvar
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  have hnum : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 / B n)) atTop (𝓝 1) := by
    simpa using hDlim 1 one_pos
  have hBpos : ∀ᶠ n : ℕ in atTop, 0 < B n := hBtop.eventually_gt_atTop 0
  have hden : Tendsto (fun n : ℕ => ν.pgfDefect (1 / B n) / (1 / B n)) atTop (𝓝[>] (0 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ => ν.pgfDefect (1 / B n) / (1 / B n)) atTop (𝓝 0) := by
      have hfin : ν.offspringMean ≠ ∞ := by rw [hcrit]; exact ENNReal.one_ne_top
      have hcomp := (tendsto_pgfDefect_div_nhdsGT_zero (ν := ν) hfin).comp
        ((tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).comp hBtop)
      have hlim : Tendsto (fun n : ℕ => ν.pgfDefect ((B n)⁻¹) / (B n)⁻¹) atTop
          (𝓝 (1 - ν.offspringMean.toReal)) := by simpa only [Function.comp_def] using hcomp
      rw [hcrit, ENNReal.toReal_one, sub_self] at hlim
      refine hlim.congr fun n => by simp only [one_div]
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < ν.pgfDefect (1 / B n) / (1 / B n) := by
      filter_upwards [hBtop.eventually_gt_atTop 1] with n hBn1
      have hBn : 0 < B n := by linarith
      exact div_pos (ν.pgfDefect_pos hcrit.le h1
        ⟨one_div_pos.mpr hBn, by rw [div_le_one hBn]; linarith⟩) (one_div_pos.mpr hBn)
    exact tendsto_nhdsWithin_iff.2 ⟨h0, hpos⟩
  have hndivB : Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
    have hden_inv := hden.inv_tendsto_nhdsGT_zero
    have hhalf : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < (n : ℝ) * ν.pgfDefect (1 / B n) :=
      hnum.eventually (Ioi_mem_nhds (by norm_num))
    have hprod : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 / B n) *
        (ν.pgfDefect (1 / B n) / (1 / B n))⁻¹) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ (hden_inv.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hhalf, hden_inv.eventually_ge_atTop 0] with n hn hge
      exact mul_le_mul_of_nonneg_right hn.le hge
    refine hprod.congr' ?_
    filter_upwards [hBpos, hden_inv.eventually_gt_atTop 0] with n hBn hpos
    have hu_pos : (0 : ℝ) < 1 / B n := one_div_pos.mpr hBn
    have hDpos : (0 : ℝ) < ν.pgfDefect (1 / B n) :=
      (div_pos_iff_of_pos_right hu_pos).mp (inv_pos.mp hpos)
    field_simp [hBn.ne', hDpos.ne']
  have hk_tendsto : Tendsto k atTop atTop := tendsto_atTop_of_tendsto_mul_div_natCast hδ hndivB hk
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0; have hmean : ν.offspringMean ≤ 1 := hcrit.le
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos (by simp [hcrit]) j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    simpa only [s] using MeasureTheory.Measure.one_sub_iterate_pgf_zero_le_one ν j
  let t : ℕ → ℝ := fun n => B n * s (k n)
  -- Stage 2: the defect relation `n D (s (k n)) / t n → 1 / ((α - 1) δ)`.
  have hRel : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (s (k n)) / t n) atTop
      (𝓝 (1 / ((α - 1) * δ))) := by
    simpa only [s, t] using tendsto_natCast_mul_pgfDefect_iterate_div hα hδ hDvar hk_tendsto hk
  let L : ℝ := ((α - 1) * δ) ^ (-1 / (α - 1))
  have hαmne : α - 1 ≠ 0 := by linarith [hα]
  have hApos : 0 < (α - 1) * δ := mul_pos (by linarith [hα]) hδ
  have hVanti : Antitone (pgfDefectRatioInv ν) := pgfDefectRatioInv_antitone
  have hVvar : IsRegularlyVarying (1 - α) (pgfDefectRatioInv ν) :=
    isRegularlyVarying_pgfDefectRatioInv hmean hDvar
  -- Stage 3: compare the regularly varying scale function at `B n` and `1 / s (k n)`.
  have hVratio : Tendsto (fun n : ℕ =>
      pgfDefectRatioInv ν (B n) / pgfDefectRatioInv ν ((s (k n))⁻¹)) atTop (𝓝 ((α - 1) * δ)) :=
    tendsto_pgfDefectRatioInv_div_iterate (ν := ν) hα hBtop hδ hDlim
      (by simpa only [s, t] using hRel) hs_pos hs_le_one
  -- Stage 4: invert the regularly varying scale function to obtain `t n → L`.
  have ha_top : Tendsto (fun n : ℕ => (s (k n))⁻¹) atTop atTop := by
    have hscomp : Tendsto (fun n : ℕ => s (k n)) atTop (𝓝[>] (0 : ℝ)) := by
      simpa only [s, Function.comp_def] using
        (tendsto_one_sub_iterate_pgf_zero_nhdsGT_zero (by simp [hcrit]) hcrit.le h1).comp
          hk_tendsto
    exact hscomp.inv_tendsto_nhdsGT_zero
  have hρneg : 1 - α < 0 := by linarith
  have hLpow : ((α - 1) * δ) ^ (1 - α)⁻¹ = L := by
    dsimp only [L]; congr 1; rw [show 1 - α = -(α - 1) by ring, inv_neg]; field_simp [hαmne]
  have ht_inv : Tendsto (fun n : ℕ => B n / (s (k n))⁻¹) atTop (𝓝 L) := by
    have h := hVvar.tendsto_div_of_tendsto_comp_div hVanti hρneg hApos ha_top hVratio
    rwa [hLpow] at h
  have ht_tendsto : Tendsto t atTop (𝓝 L) := by
    refine ht_inv.congr' ?_; filter_upwards with n; dsimp only [t]; rw [div_inv_eq_mul]
  simpa only [L, t, s] using ht_tendsto
/-- **Extinction at the stable scale.** Let `f = pgf id ν`, so `1 - f^[j] 0` is the probability
that the Galton–Watson process with offspring law `ν` is alive at generation `j`. If the
Łukasiewicz walk divided by `B n` converges in distribution to `S₀(α, 1, s_α, m_α)`
(`1 < α < 2`) and `k n * B n / n → δ > 0`, then
`B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`. -/
theorem tendsto_mul_one_sub_pgf_iterate {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ}
  (hα : α ∈ Ioo 1 2) (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x
  i : ℝ) - 1)) / B n) ∂(Measure.infinitePi fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1
  (stableScale α) (stableLocation α))))) {δ : ℝ} (hδ : 0 < δ) {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦
  (k n : ℝ) * B n / n) atTop (𝓝 δ)) : Tendsto (fun n : ℕ ↦ B n * (1 - (pgf id ν)^[k n] 0)) atTop (𝓝
  (((α - 1) * δ) ^ (-1 / (α - 1)))) := by
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQstable : IsStableLawWithIndex α Q := by
    simpa only [Q] using isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  let : IsProbabilityMeasure Q := hQstable.isProbabilityMeasure
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := by
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < (k n : ℝ) * B n / n := hk.eventually (Ioi_mem_nhds hδ)
    filter_upwards [eventually_gt_atTop 0, hpos] with n hn hkn
    have hprod : 0 < (k n : ℝ) * B n := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hkn
    exact pos_of_mul_pos_right hprod (Nat.cast_nonneg (α := ℝ) (k n))
  have hBtop : Tendsto B atTop atTop :=
    tendsto_norming_atTop_of_forall_integral_tendsto hQstable.not_isDegenerate hB
      (by simpa only [Q] using hconv)
  have hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α)) := fun y hy => tendsto_natCast_mul_pgfDefect_div hα hconv hy
  exact tendsto_mul_one_sub_iterate_pgf_zero hα.1 hBtop hδ hDlim hk
end TauCeti.Probability
