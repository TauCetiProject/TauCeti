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
Laplace exponent `λ ^ α` (`1 < α < 2`) along a norming `B`, we prove
`TauCeti.Probability.tendsto_mul_one_sub_pgf_iterate`: at time scale `k n ∼ δ n / B n`,
`B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`.

Criticality of the offspring law and the eventual positivity of `B` are derived from the limit
hypotheses of the main theorem.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281, Société Mathématique de France, 2002, Theorem 2.3.2 and condition (2.28), p. 53.
* R. S. Slack, *A branching process with mean one and possibly infinite variance*, Z.
  Wahrscheinlichkeitstheorie verw. Gebiete 9 (1968), 139–145; I. Kortchemski, *A simple proof of
  Duquesne's theorem on contour processes of conditioned Galton–Watson trees*, Séminaire de
  Probabilités XLV (2013), 537–558.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  theorem `Survival.tendsto_survivalProb_scaled` in `BGW.StableTrees`; earlier Lean formalization,
  proof here independent.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace MeasureTheory.Measure
/-- The scale function `t ↦ D ((max 1 t)⁻¹) / (max 1 t)⁻¹` used to invert the defect. -/
private noncomputable def pgfDefectRatioInv (ν : Measure ℕ) (t : ℝ) : ℝ :=
  ν.pgfDefect ((max 1 t)⁻¹) / (max 1 t)⁻¹
/-- For `t ≥ 1`, `pgfDefectRatioInv ν t = t * D (t⁻¹)`. -/
private theorem pgfDefectRatioInv_eq_of_one_le {ν : Measure ℕ} {t : ℝ} (ht : 1 ≤ t) :
    pgfDefectRatioInv ν t = t * ν.pgfDefect t⁻¹ := by
  unfold pgfDefectRatioInv
  rw [max_eq_right ht, div_inv_eq_mul, mul_comm]
/-- For mean at most one, `pgfDefectRatioInv ν` is antitone. -/
private theorem pgfDefectRatioInv_antitone {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean ≤ 1) : Antitone (pgfDefectRatioInv ν) := by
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
  simpa only [pgfDefectRatioInv] using h
end MeasureTheory.Measure
namespace TauCeti.Probability
open MeasureTheory.Measure
/-- If the defect is regularly varying of index `α` at `0` and `ν.offspringMean ≤ 1`, then
`pgfDefectRatioInv ν` is regularly varying of index `1 - α`. -/
private theorem isRegularlyVarying_pgfDefectRatioInv {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) :
    IsRegularlyVarying (1 - α) (pgfDefectRatioInv ν) := by
  have hD := isRegularlyVarying_pgfDefect_inv hmean hDvar
  have hmul : IsRegularlyVarying (1 - α) (fun t : ℝ => t * ν.pgfDefect t⁻¹) := by
    have h := (isRegularlyVarying_rpow (1 : ℝ)).mul hD
    simpa only [Real.rpow_one, sub_eq_add_neg] using h
  refine hmul.congr ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact (pgfDefectRatioInv_eq_of_one_le ht).symm
/-- **Transfer estimate:** if `1 < α`, `ν.offspringMean ≤ 1`, `B → ∞`, `δ > 0`,
`n D (y / B n) → y ^ α`, `D` is regularly varying of index `α` at `0`, `k n → ∞`, and
`k n * B n / n → δ`, then `B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`. -/
private theorem tendsto_mul_pgfIterateSurvival {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} {B : ℕ → ℝ} {δ : ℝ} {k : ℕ → ℕ} (hα : 1 < α) (hmean : ν.offspringMean ≤ 1)
    (hBtop : Tendsto B atTop atTop) (hδ : 0 < δ)
    (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α)))
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α)))
    (hk_tendsto : Tendsto k atTop atTop)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) * B n / n) atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ => B n * (1 - (pgf id ν)^[k n] 0)) atTop
      (𝓝 (((α - 1) * δ) ^ (-1 / (α - 1)))) := by
  have hcrit : ν.offspringMean = 1 :=
    offspringMean_eq_one_of_tendsto_pgfDefect_div hα hmean hDvar
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_div hDvar
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := hBtop.eventually_gt_atTop 0
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos hcrit0 j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    simpa only [s] using pgfIterateSurvival_le_one (ν := ν) j
  have hs_tendsto0 : Tendsto s atTop (𝓝 0) := by
    simpa only [s] using tendsto_pgfIterateSurvival_zero (ν := ν) hcrit.le h1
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
/-- **Extinction at the stable scale.** Let `ν` be an offspring law whose Łukasiewicz walk has
the spectrally positive `α`-stable limit `S₀(α, 1, s_α, m_α)` with `1 < α < 2` along the norming
`B`, and let `f` be its offspring generating function. Then `ν` is critical and `B` is eventually
positive. If `δ > 0` and `k n * B n / n → δ`, then
`B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`. -/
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
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQstable : IsStableLawWithIndex α Q := by
    simpa only [Q] using isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  let : IsProbabilityMeasure Q := hQstable.isProbabilityMeasure
  have hcrit : ν.offspringMean = 1 :=
    offspringMean_eq_one_of_tendstoInDistribution hQstable hα.1 hconv
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hindep : iIndepFun X P := by simpa only [P, X] using hhiid.iIndepFun
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => by
    simpa only [P, X] using hhiid.identDistrib i 0
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n)
      atTop id (fun _ : ℕ => P) Q := by
    simpa only [P, X, Q] using
      tendstoInDistribution_sum_centered_infinitePi (ν := ν) (Q := Q)
        (by simpa only [Q] using hconv)
  have hconvQ0 : TendstoInDistribution
      (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n) atTop id (fun _ : ℕ => P) Q := by
    simpa only [sub_zero] using hconvQ
  have hBtop : Tendsto B atTop atTop :=
    ProbabilityTheory.iIndepFun.tendsto_norming_atTop hindep (b := fun _ : ℕ => (0 : ℝ))
      hident hB hQstable.not_isDegenerate hconvQ0
  have hBratio_prop : ∀ {m n : ℕ → ℕ}, Tendsto n atTop atTop →
      Tendsto (fun j : ℕ => (m j : ℝ) / (n j)) atTop (𝓝 1) →
      Tendsto (fun j : ℕ => B (m j) / B (n j)) atTop (𝓝 1) := by
    intro m n hn hmn
    have h := ProbabilityTheory.iIndepFun.tendsto_norming_div hindep (a := B) (ν := Q)
      (b := fun _ : ℕ => (0 : ℝ)) hident hB hQstable hconvQ0 hn hmn
    simpa using h
  have hBconsecutive : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1) := by
    have hratio : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) / (j : ℝ)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, inv_div, Nat.cast_add, Nat.cast_one, inv_one] using
        (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
    have h := hBratio_prop (m := fun n : ℕ => n + 1) (n := fun n : ℕ => n) tendsto_id hratio
    simpa only [Function.comp_apply] using h
  have hX0int : Integrable (X 0) P :=
    ProbabilityTheory.iIndepFun.integrable_of_tendstoInDistribution hindep hident hQstable hα.1
      hconvQ
  have hBdivn : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0) := by
    exact Pairwise.tendsto_norming_div_natCast_of_integrable
      (X := X) (P := P) (a := B) (b := fun _ : ℕ => (0 : ℝ)) (ν := Q)
      (fun _ _ hij => hindep.indepFun hij) hident hX0int hQstable.not_isDegenerate hconvQ0
  have hBdivn_pos : Tendsto (fun n : ℕ => B n / n) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hBdivn, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hB] with n hn hBn
    exact div_pos hBn (by exact_mod_cast hn)
  have hndivB : Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
    have h := hBdivn_pos.inv_tendsto_nhdsGT_zero
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Pi.inv_apply, inv_div]
  have hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α)) :=
    fun y hy => tendsto_natCast_mul_pgfDefect_div hα hB hconv hy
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
  have ht := tendsto_mul_pgfIterateSurvival hα.1 hcrit.le hBtop hδ hDlim hDvar hk_tendsto hk
  exact ht
end TauCeti.Probability
