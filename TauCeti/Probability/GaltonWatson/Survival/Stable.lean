/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Survival.ExtinctionDefect
/-!
# Extinction at the stable scale

For an offspring law whose Łukasiewicz walk has the spectrally positive `α`-stable limit with
Laplace exponent `λ ^ α` (`1 < α < 2`) along a positive norming `B`, we prove
`TauCeti.Probability.tendsto_mul_one_sub_pgf_iterate`: at time scale `k n ∼ δ n / B n`,
`B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
open MeasureTheory.Measure
/-- Stable convergence gives `B → ∞`, `B (n + 1) / B n → 1`, and `n / B n → ∞`. -/
theorem tendsto_norming_and_ratio_and_natCast_div {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} {B : ℕ → ℝ} (hα : α ∈ Ioo 1 2) (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈
    Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y
    ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) :
    Tendsto B atTop atTop ∧ Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
  classical
  -- Stage 1: norming and moment consequences of convergence in distribution.
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQstable : IsStableLawWithIndex α Q := by
    simpa only [Q] using isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  let : IsProbabilityMeasure Q := hQstable.isProbabilityMeasure
  have hndegQ : ¬ IsDegenerate Q := hQstable.not_isDegenerate
  have hwalk := iIndepFun_centered_infinitePi_and_tendstoInDistribution (ν := ν) (Q := Q) (B := B)
    (by simpa only [Q] using hconv)
  have hindep : iIndepFun X P := by simpa only [P, X] using hwalk.1
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => by
    simpa only [P, X] using hwalk.2.1 i
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n)
      atTop id (fun _ : ℕ => P) Q := by simpa only [P, X] using hwalk.2.2
  have hconvQ0 : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => P) Q := by simpa only [sub_zero] using hconvQ
  obtain ⟨hBtop, hX0int, _⟩ :=
    tendsto_norming_atTop_and_integrable_centered_and_integral_eq_zero_of_tendstoInDistribution
      (ν := ν) (Q := Q) (B := B) hQstable hα.1 hB (by simpa only [Q] using hconv)
  -- Stage 2: ratios of the norming constants and the consecutive ratio.
  have hBconsecutive : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1) := by
    have hratio : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) / (j : ℝ)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, inv_div, Nat.cast_add, Nat.cast_one, inv_one] using
        (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
    have h := ProbabilityTheory.iIndepFun.tendsto_norming_div hindep (a := B) (ν := Q)
      (b := fun _ : ℕ => (0 : ℝ)) hident hB hQstable hconvQ0
      (m := fun n : ℕ => n + 1) (n := fun n : ℕ => n) tendsto_id hratio
    simpa only [Function.comp_apply, Real.one_rpow] using h
  -- Stage 3: the norming is negligible against `n`, hence `n / B n → ∞`.
  have hBdivn : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0) := by
    exact Pairwise.tendsto_norming_div_natCast_of_integrable
      (X := X) (P := P) (a := B) (b := fun _ : ℕ => (0 : ℝ)) (ν := Q)
      (fun _ _ hij => hindep.indepFun hij) hident hX0int hndegQ hconvQ0
  have hBdivn_pos : Tendsto (fun n : ℕ => B n / n) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hBdivn, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hB] with n hn hBn
    exact div_pos hBn (by exact_mod_cast hn)
  have hndivB : Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
    have h := hBdivn_pos.inv_tendsto_nhdsGT_zero
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Pi.inv_apply, inv_div]
  exact ⟨hBtop, hBconsecutive, hndivB⟩
/-- The scale function `V t = D ((max 1 t)⁻¹) / (max 1 t)⁻¹` used to invert the defect. -/
noncomputable def pgfDefectV (ν : Measure ℕ) (t : ℝ) : ℝ :=
  ν.pgfDefect ((max 1 t)⁻¹) / (max 1 t)⁻¹
/-- For `t ≥ 1`, `pgfDefectV ν t = t * D (t⁻¹)`. -/
theorem pgfDefectV_eq_of_one_le {ν : Measure ℕ} {t : ℝ} (ht : 1 ≤ t) :
    pgfDefectV ν t = t * ν.pgfDefect t⁻¹ := by
  unfold pgfDefectV
  rw [max_eq_right ht, div_inv_eq_mul, mul_comm]
/-- For mean at most one, `pgfDefectV ν` is antitone. -/
theorem pgfDefectV_antitone {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean ≤ 1) : Antitone (pgfDefectV ν) := by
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
  have h := MeasureTheory.Measure.monotoneOn_pgfDefect_div ν hcrit hmem_b hmem_a hinv_le
  simpa only [pgfDefectV] using h
/-- If the defect is regularly varying of index `α`, so is `pgfDefectV ν` with index `1 - α`. -/
theorem pgfDefectV_regularlyVarying {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : IsRegularlyVarying (1 - α) (pgfDefectV ν) := by
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_div hDvar
  have hUvar : IsRegularlyVarying (α - 2) (pgfDefectU ν) :=
    pgfDefectU_regularlyVarying hmean hDvar
  have hVeq : pgfDefectV ν =ᶠ[atTop] (fun t : ℝ => (t * pgfDefectU ν t)⁻¹) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hDpos : 0 < ν.pgfDefect t⁻¹ :=
      ν.pgfDefect_pos hmean h1 ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
    unfold pgfDefectV
    rw [max_eq_right ht, pgfDefectU_of_one_le ν ht]
    field_simp [htpos.ne', hDpos.ne']
  have hmul : IsRegularlyVarying (1 + (α - 2)) (fun t : ℝ => t * pgfDefectU ν t) := by
    simpa only [Real.rpow_one] using (isRegularlyVarying_rpow (1 : ℝ)).mul hUvar
  have hinv : IsRegularlyVarying (-(1 + (α - 2))) (fun t : ℝ => (t * pgfDefectU ν t)⁻¹) :=
    hmul.inv
  have hidx : -(1 + (α - 2)) = 1 - α := by ring
  simpa only [hidx] using hinv.congr hVeq.symm
/-- The transfer estimate from an iterate asymptotic to the stable extinction scale. -/
theorem tendsto_mul_pgfIterateSurvival {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} {B : ℕ → ℝ} {δ : ℝ} {k : ℕ → ℕ} (hα : 1 < α) (hcrit : ν.offspringMean = 1)
    (hBtop : Tendsto B atTop atTop) (hδ : 0 < δ)
    (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α)))
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α)))
    (hiter_k : Tendsto (fun n : ℕ => (k n : ℝ) * ν.pgfDefect (pgfIterateSurvival ν (k n)) /
      pgfIterateSurvival ν (k n)) atTop (𝓝 (1 / (α - 1)))) (hk_tendsto : Tendsto k atTop atTop)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) * B n / n) atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ => B n * pgfIterateSurvival ν (k n)) atTop
      (𝓝 (((α - 1) * δ) ^ (-1 / (α - 1)))) := by
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_div hDvar
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := hBtop.eventually_gt_atTop 0
  let s : ℕ → ℝ := pgfIterateSurvival ν
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s, pgfIterateSurvival] using one_sub_iterate_pgf_zero_pos hcrit0 j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    simpa only [s] using pgfIterateSurvival_le_one j
  have hs_tendsto0 : Tendsto s atTop (𝓝 0) := by
    simpa only [s] using tendsto_pgfIterateSurvival_zero hcrit.le h1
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
  have hVanti : Antitone (pgfDefectV ν) := pgfDefectV_antitone hcrit.le
  have hVvar : IsRegularlyVarying (1 - α) (pgfDefectV ν) :=
    pgfDefectV_regularlyVarying hcrit.le hDvar
  -- Stage 2: compare the regularly varying scale function at `B n` and `1 / s (k n)`.
  have hVratio : Tendsto (fun n : ℕ => pgfDefectV ν (B n) / pgfDefectV ν ((s (k n))⁻¹)) atTop
      (𝓝 ((α - 1) * δ)) := by
    have hD1 : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 / B n)) atTop (𝓝 1) := by
      simpa using hDlim 1 one_pos
    have hB1 : ∀ᶠ n : ℕ in atTop, 1 ≤ B n := hBtop.eventually (eventually_ge_atTop 1)
    have hsn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (s (k n))⁻¹ := by
      filter_upwards with n
      exact (one_le_inv₀ (hs_pos (k n))).2 (hs_le_one (k n))
    have hEq_event : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * ν.pgfDefect (1 / B n)) / ((n : ℝ) * ν.pgfDefect (s (k n)) / t n) =
          pgfDefectV ν (B n) / pgfDefectV ν ((s (k n))⁻¹) := by
      filter_upwards [hB1, hsn1, eventually_gt_atTop (0 : ℕ)] with n hBn1 hsn1 hn
      have hBnpos : 0 < B n := lt_of_lt_of_le zero_lt_one hBn1
      have hsnpos : 0 < s (k n) := hs_pos (k n)
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
      have hV1 : pgfDefectV ν (B n) = B n * ν.pgfDefect (1 / B n) := by
        rw [pgfDefectV_eq_of_one_le hBn1, one_div]
      have hV2 : pgfDefectV ν ((s (k n))⁻¹) = ν.pgfDefect (s (k n)) / s (k n) := by
        rw [pgfDefectV_eq_of_one_le hsn1, inv_inv, div_eq_mul_inv, mul_comm]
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
  -- Stage 3: invert the regularly varying scale function `V` to obtain `t n → L`.
  have ha_top : Tendsto (fun n : ℕ => (s (k n))⁻¹) atTop atTop := by
    have hscomp : Tendsto (fun n : ℕ => s (k n)) atTop (𝓝 0) :=
      hs_tendsto0.comp hk_tendsto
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
/-- **Extinction at the stable scale:** `B n * s (k n) → ((α - 1) δ) ^ (-1 / (α - 1))`. -/
theorem tendsto_mul_one_sub_pgf_iterate {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    {B : ℕ → ℝ} (hα : α ∈ Ioo 1 2) (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
    fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y
      ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) * B n / n) atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ ↦ B n * (1 - (pgf id ν)^[k n] 0)) atTop
      (𝓝 (((α - 1) * δ) ^ (-1 / (α - 1)))) := by
  classical
  -- Stage 1: derive positivity of the norming, criticality and the stable-limit consequences.
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := by
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < (k n : ℝ) * B n / n :=
      hk.eventually (Ioi_mem_nhds hδ)
    filter_upwards [eventually_gt_atTop 0, hpos] with n hn hkn
    have hprod : 0 < (k n : ℝ) * B n := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hkn
    exact pos_of_mul_pos_right hprod (Nat.cast_nonneg (α := ℝ) (k n))
  have hQstable : IsStableLawWithIndex α
      (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  have hcrit : ν.offspringMean = 1 :=
    offspringMean_eq_one_of_tendstoInDistribution hQstable hα.1 hB hconv
  obtain ⟨hBtop, hBratio_prop, hndivB⟩ := tendsto_norming_and_ratio_and_natCast_div hα hB hconv
  have hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α)) :=
    fun y hy => tendsto_natCast_mul_pgfDefect_div hα hB hconv hy
  have hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α)) :=
    fun c hc => tendsto_pgfDefect_mul_div_nhdsGT_zero hcrit.le hBtop hBratio_prop hDlim hc
  -- Stage 2: define the survival sequence.
  let s : ℕ → ℝ := pgfIterateSurvival ν
  -- Stage 3: Slack's iterate asymptotic.
  have hiter := tendsto_natCast_mul_pgfDefect_one_sub_iterate_pgf_zero_div hα.1 hcrit.le hDvar
  have hiter_s : Tendsto (fun j : ℕ => (j : ℝ) * ν.pgfDefect (s j) / s j) atTop
      (𝓝 (1 / (α - 1))) := by
    simpa only [s, pgfIterateSurvival] using hiter
  -- Stage 4: the index `k n` tends to infinity and the iterate asymptotic transfers to it.
  have hk_tendsto : Tendsto k atTop atTop := by
    have hprod_k := hndivB.atTop_mul_pos hδ hk
    have hk_real : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop := by
      refine hprod_k.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hB] with n hn hBn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
      have hBn' := hBn.ne'
      field_simp [hnR, hBn']
    exact (tendsto_natCast_atTop_iff (R := ℝ)).1 hk_real
  have hiter_k : Tendsto (fun n : ℕ => (k n : ℝ) * ν.pgfDefect (s (k n)) / s (k n)) atTop
      (𝓝 (1 / (α - 1))) :=
    hiter_s.comp hk_tendsto
  -- Stage 5: transfer the iterate asymptotic to the moving index `k n` and rescale.
  have hiter_k' : Tendsto (fun n : ℕ => (k n : ℝ) * ν.pgfDefect (pgfIterateSurvival ν (k n)) /
    pgfIterateSurvival ν (k n)) atTop (𝓝 (1 / (α - 1))) := by
    simpa only [s] using hiter_k
  have ht := tendsto_mul_pgfIterateSurvival hα.1 hcrit hBtop hδ hDlim hDvar hiter_k'
    hk_tendsto hk
  simpa only [pgfIterateSurvival] using ht
end TauCeti.Probability
