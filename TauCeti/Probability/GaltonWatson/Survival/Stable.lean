/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Survival.ExtinctionDefect
public import TauCeti.Probability.GaltonWatson.Survival.Slack
public import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
/-!
# Extinction at the stable scale
For an offspring law whose Łukasiewicz walk has the spectrally positive `α`-stable limit with
Laplace exponent `λ ^ α` (`1 < α < 2`) along a norming `B`, at time scale `k n ∼ δ n / B n` we
prove `B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`; criticality and positivity of `B`
are derived from the limit hypotheses.
## References
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281, Société Mathématique de France, 2002, Theorem 2.3.2 and condition (2.28), p. 53.
* R. S. Slack, *A branching process with mean one and possibly infinite variance*, Z.
  Wahrscheinlichkeitstheorie verw. Gebiete 9 (1968), 139–145; I. Kortchemski, *A simple proof of
  Duquesne's theorem on contour processes of conditioned Galton–Watson trees*, Séminaire de
  Probabilités XLV (2013), 537–558.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  theorem `Survival.tendsto_survivalProb_scaled` in `BGW.StableTrees`; earlier Lean formalization,
  proof here independent. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace MeasureTheory.Measure
private noncomputable def pgfDefectRatioInv (ν : Measure ℕ) (t : ℝ) : ℝ :=
  ν.pgfDefect ((max 1 t)⁻¹) / (max 1 t)⁻¹
private theorem pgfDefectRatioInv_eq_of_one_le {ν : Measure ℕ} {t : ℝ} (ht : 1 ≤ t) :
    pgfDefectRatioInv ν t = t * ν.pgfDefect t⁻¹ := by
  unfold pgfDefectRatioInv
  rw [max_eq_right ht, div_inv_eq_mul, mul_comm]
private theorem pgfDefectRatioInv_antitone {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) : Antitone (pgfDefectRatioInv ν) := by
  intro a b hab
  have hmax : max 1 a ≤ max 1 b := max_le_max le_rfl hab
  have hmem_a : (max 1 a)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)),
      inv_le_one_of_one_le₀ (le_max_left _ _)⟩
  have hmem_b : (max 1 b)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)),
      inv_le_one_of_one_le₀ (le_max_left _ _)⟩
  have hinv_le : (max 1 b)⁻¹ ≤ (max 1 a)⁻¹ :=
    inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
  have h := MeasureTheory.Measure.monotoneOn_pgfDefect_div ν hmean hmem_b hmem_a hinv_le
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
  refine hmul.congr ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact (pgfDefectRatioInv_eq_of_one_le ht).symm
private theorem tendsto_mul_one_sub_iterate_pgf_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} {B : ℕ → ℝ} {δ : ℝ} {k : ℕ → ℕ} (hα : 1 < α) (hmean : ν.offspringMean ≤ 1)
    (hBtop : Tendsto B atTop atTop) (hδ : 0 < δ)
    (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α)))
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) (hk_tendsto : Tendsto k atTop atTop)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) * B n / n) atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ => B n * (1 - (pgf id ν)^[k n] 0)) atTop
      (𝓝 (((α - 1) * δ) ^ (-1 / (α - 1)))) := by
  have hcrit : ν.offspringMean = 1 :=
    offspringMean_eq_one_of_tendsto_pgfDefect_mul_div hα hmean hDvar
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := hBtop.eventually_gt_atTop 0
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos hcrit0 j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    simpa only [s] using one_sub_iterate_pgf_zero_le_one (ν := ν) j
  have hs_tendsto0 : Tendsto s atTop (𝓝 0) := by
    simpa only [s] using tendsto_one_sub_iterate_pgf_zero (ν := ν) hcrit.le h1
  let t : ℕ → ℝ := fun n => B n * s (k n)
  have hnkB : Tendsto (fun n : ℕ => (n : ℝ) / ((k n : ℝ) * B n)) atTop (𝓝 δ⁻¹) := by
    have h := hk.inv₀ hδ.ne'
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk_tendsto.eventually_gt_atTop 0, hB] with n hn hkn hBn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    have hknR : (k n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hkn)
    have hBn' := hBn.ne'
    field_simp [hnR, hknR, hBn']
  -- Stage 1: derive `n D (s (k n)) / t n → 1 / ((α - 1) δ)`.
  have hiter_k : Tendsto (fun n : ℕ => (k n : ℝ) * ν.pgfDefect (s (k n)) / s (k n)) atTop
      (𝓝 (1 / (α - 1))) := by
    have h := (tendsto_natCast_mul_pgfDefect_one_sub_iterate_pgf_zero_div hα hmean hDvar).comp
      hk_tendsto
    simpa only [Function.comp_def, s] using h
  have hRel : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (s (k n)) / t n) atTop (𝓝 (1 / ((α - 1) *
    δ))) := by
    have hprod := hiter_k.mul hnkB
    have hlimval : (1 / (α - 1)) * δ⁻¹ = 1 / ((α - 1) * δ) := by
      have hαne : (α - 1) ≠ 0 := by linarith
      field_simp [hαne, hδ.ne']
    rw [hlimval] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk_tendsto.eventually_gt_atTop 0, hB] with n hn hkn hBn
    have hknR : (k n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hkn)
    have hsk := (hs_pos (k n)).ne'
    have hBn' := hBn.ne'
    dsimp only [t, s]
    field_simp [hknR, hsk, hBn']
  let L : ℝ := ((α - 1) * δ) ^ (-1 / (α - 1))
  have hαmpos : 0 < α - 1 := by linarith [hα]
  have hApos : 0 < (α - 1) * δ := mul_pos hαmpos hδ
  have hαmne : α - 1 ≠ 0 := hαmpos.ne'
  have hVanti : Antitone (pgfDefectRatioInv ν) := pgfDefectRatioInv_antitone hmean
  have hVvar : IsRegularlyVarying (1 - α) (pgfDefectRatioInv ν) :=
    isRegularlyVarying_pgfDefectRatioInv hmean hDvar
  -- Stage 2: compare the regularly varying scale function at `B n` and `1 / s (k n)`.
  have hVratio : Tendsto (fun n : ℕ =>
      pgfDefectRatioInv ν (B n) / pgfDefectRatioInv ν ((s (k n))⁻¹)) atTop
      (𝓝 ((α - 1) * δ)) := by
    have hD1 : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 / B n)) atTop (𝓝 1) := by
      simpa using hDlim 1 one_pos
    have hB1 : ∀ᶠ n : ℕ in atTop, 1 ≤ B n := hBtop.eventually (eventually_ge_atTop 1)
    have hsn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (s (k n))⁻¹ := by
      filter_upwards with n
      exact (one_le_inv₀ (hs_pos (k n))).2 (hs_le_one (k n))
    have hEq_event : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * ν.pgfDefect (1 / B n)) / ((n : ℝ) * ν.pgfDefect (s (k n)) / t n) =
          pgfDefectRatioInv ν (B n) / pgfDefectRatioInv ν ((s (k n))⁻¹) := by
      filter_upwards [hB1, hsn1, eventually_gt_atTop (0 : ℕ)] with n hBn1 hsn1 hn
      have hBnpos : 0 < B n := lt_of_lt_of_le zero_lt_one hBn1
      have hsnpos : 0 < s (k n) := hs_pos (k n)
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
      have hV1 : pgfDefectRatioInv ν (B n) = B n * ν.pgfDefect (1 / B n) := by
        rw [pgfDefectRatioInv_eq_of_one_le hBn1, one_div]
      have hV2 : pgfDefectRatioInv ν ((s (k n))⁻¹) = ν.pgfDefect (s (k n)) / s (k n) := by
        rw [pgfDefectRatioInv_eq_of_one_le hsn1, inv_inv, div_eq_mul_inv, mul_comm]
      have hDspos : ν.pgfDefect (s (k n)) ≠ 0 :=
        (ν.pgfDefect_pos hcrit.le h1 ⟨hsnpos, hs_le_one (k n)⟩).ne'
      rw [hV1, hV2]
      dsimp only [t]
      field_simp [hBnpos.ne', hsnpos.ne', hnR, hDspos]
    have hlim := hD1.div hRel (one_div_ne_zero hApos.ne')
    have hlimval : 1 / (1 / ((α - 1) * δ)) = (α - 1) * δ := by
      field_simp [hApos.ne']
    rw [hlimval] at hlim
    exact hlim.congr' hEq_event
  -- Stage 3: invert the regularly varying scale function to obtain `t n → L`.
  have ha_top : Tendsto (fun n : ℕ => (s (k n))⁻¹) atTop atTop := by
    have hscomp : Tendsto (fun n : ℕ => s (k n)) atTop (𝓝 0) := hs_tendsto0.comp hk_tendsto
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < s (k n) := Eventually.of_forall fun n => hs_pos (k n)
    exact (tendsto_nhdsWithin_iff.2 ⟨hscomp, hpos⟩).inv_tendsto_nhdsGT_zero
  have hρneg : 1 - α < 0 := by linarith
  have hLpow : ((α - 1) * δ) ^ (1 - α)⁻¹ = L := by
    dsimp only [L]
    congr 1
    rw [show 1 - α = -(α - 1) by ring, inv_neg]
    field_simp [hαmne]
  have ht_inv : Tendsto (fun n : ℕ => B n / (s (k n))⁻¹) atTop (𝓝 L) := by
    have h := hVvar.tendsto_div_of_tendsto_comp_div hVanti hρneg hApos ha_top hVratio
    rwa [hLpow] at h
  have ht_tendsto : Tendsto t atTop (𝓝 L) := by
    refine ht_inv.congr' ?_
    filter_upwards with n
    dsimp only [t]
    rw [div_inv_eq_mul]
  simpa only [L, t, s] using ht_tendsto
/-- **Extinction at the stable scale.** Let `ν` be an offspring law whose centered sums divided by
`B n` converge in distribution to the spectrally positive `α`-stable limit
`S₀(α, 1, s_α, m_α)` with `1 < α < 2`, and let `f` be its offspring generating function. If
`δ > 0` and `k n * B n / n → δ`, then
`B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`. -/
theorem tendsto_mul_one_sub_pgf_iterate {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    {B : ℕ → ℝ} (hα : α ∈ Ioo 1 2) (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
    fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y
      ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) * B n / n) atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ ↦ B n * (1 - (pgf id ν)^[k n] 0)) atTop
      (𝓝 (((α - 1) * δ) ^ (-1 / (α - 1)))) := by
  -- Stage 1: derive positivity of the norming, criticality and the stable-limit consequences.
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := by
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < (k n : ℝ) * B n / n := hk.eventually (Ioi_mem_nhds hδ)
    filter_upwards [eventually_gt_atTop 0, hpos] with n hn hkn
    have hprod : 0 < (k n : ℝ) * B n := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hkn
    exact pos_of_mul_pos_right hprod (Nat.cast_nonneg (α := ℝ) (k n))
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQstable : IsStableLawWithIndex α Q := by
    simpa only [Q] using isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  let : IsProbabilityMeasure Q := hQstable.isProbabilityMeasure
  have hcrit : ν.offspringMean = 1 :=
    offspringMean_eq_one_of_tendstoInDistribution hQstable hα.1 hconv
  have hBtop : Tendsto B atTop atTop :=
    tendsto_norming_atTop_centered_infinitePi hQstable.not_isDegenerate hB
      (by simpa only [Q] using hconv)
  have hBconsecutive : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1) :=
    tendsto_norming_div_succ_centered_infinitePi hQstable hB (by simpa only [Q] using hconv)
  have hndivB : Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop :=
    tendsto_natCast_div_norming_centered_infinitePi hQstable hα.1 hB
      (by simpa only [Q] using hconv)
  have hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α)) := fun y hy => tendsto_natCast_mul_pgfDefect_div hα hB hconv hy
  have hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α)) :=
    fun c hc => tendsto_pgfDefect_mul_div_nhdsGT_zero hcrit.le hBtop hBconsecutive hDlim hc
  -- Stage 2: the index `k n` tends to infinity.
  have hk_tendsto : Tendsto k atTop atTop := by
    have hprod_k := hndivB.atTop_mul_pos hδ hk
    have hk_real : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop := by
      refine hprod_k.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hB] with n hn hBn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
      have hBn' := hBn.ne'
      field_simp [hnR, hBn']
    exact (tendsto_natCast_atTop_iff (R := ℝ)).1 hk_real
  -- Stage 3: transfer the iterate asymptotic along `k` to the moving index and rescale.
  have ht := tendsto_mul_one_sub_iterate_pgf_zero hα.1 hcrit.le hBtop hδ hDlim hDvar hk_tendsto hk
  exact ht
end TauCeti.Probability
