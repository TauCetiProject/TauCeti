/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
public import TauCeti.Probability.InfinitelyDivisible.ScaledRoot
public import TauCeti.Probability.Distributions.Stable.LevyMeasure.SpectrallyPositiveStableTriplet
/-!
# Convergence away from zero for scaled roots
For i.i.d. real summands with partial sums `S n`, norming `a n` and centering `b n`, if
`(S n - b n) / a n` converges to `ν` with triplet `T`, then `n E[f ((X 0 - b n / n) / a n)]` →
`∫ f dT.levyMeasure` for bounded continuous `f` vanishing near `0`. The uncentered case is the same
for `X 0 / B n`, and eventual positivity of `B` follows for a spectrally positive stable limit. -/
public section
noncomputable section
open MeasureTheory Filter Set TauCeti TauCeti.Probability Real
open scoped ENNReal NNReal Topology
namespace ProbabilityTheory.iIndepFun
/-- For i.i.d. summands with sums `S n`, norming `a n` and centering `b n`, if
`(S n - b n) / a n` converges to `ν` with triplet `T`, then `n E[f ((X 0 - b n / n) / a n)]`
tends to `∫ f dT.levyMeasure` for bounded continuous `f` vanishing near `0`. -/
theorem tendsto_natCast_mul_integral_comp_sub_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν] {T : LevyTriplet} (hT : HasLevyTriplet ν T)
  {a b : ℕ → ℝ} (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - b n) / a
  n) atTop id (fun _ : ℕ => P) ν) {f : ℝ → ℝ} (hf : Continuous f) {C ε : ℝ} (hC : ∀ r, |f r| ≤ C)
  (hε : 0 < ε) (hf0 : ∀ r, |r| < ε → f r = 0) : Tendsto (fun n : ℕ => n * ∫ ω, f ((X 0 ω - b n / n)
  / a n) ∂P) atTop (𝓝 (∫ r, f r ∂T.levyMeasure)) := by
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  let ρ : ℕ → Measure ℝ := fun n => (P.map (X 0)).map fun x => (x - b n / n) / a n
  have hrows := (hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident (ν := ν) (a := a)
    (b := b)).1 hconv
  have hρprob (n : ℕ) : IsProbabilityMeasure (ρ n) := by unfold ρ; infer_instance
  have hav : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0∞) • ρ n) T.levyMeasure :=
    hrows.tendstoAwayFromZero_of_iid tendsto_id hT
  have hfin := hav.tendsto_integral (f := f) hf hC hε hf0
  have hmap : Tendsto (fun n : ℕ => n * ∫ ω, f ((X 0 ω - b n / n) / a n) ∂P) atTop
      (𝓝 (∫ r, f r ∂T.levyMeasure)) := by
    refine hfin.congr' ?_; filter_upwards with n
    rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1
    have hint_eq : (∫ r, f r ∂ρ n) = ∫ ω, f ((X 0 ω - b n / n) / a n) ∂P := by
      have hg : Measurable fun x : ℝ => (x - b n / n) / a n := by fun_prop
      have hmap_eq : ρ n = P.map fun ω => (X 0 ω - b n / n) / a n := by
        dsimp only [ρ]; exact AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX
      rw [hmap_eq]; exact integral_map (hg.comp_aemeasurable hX) hf.measurable.aestronglyMeasurable
    rw [hint_eq]
  exact hmap
/-- For i.i.d. summands with sums `S n` and norming `B n`, if `S n / B n` converges to `ν` with
triplet `T`, then `n E[f (X 0 / B n)] → ∫ f dT.levyMeasure` for bounded continuous `f`
vanishing near `0`. -/
theorem tendsto_natCast_mul_integral_comp_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν] {T : LevyTriplet} (hT : HasLevyTriplet ν T)
  {B : ℕ → ℝ} (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop
  id (fun _ : ℕ => P) ν) {f : ℝ → ℝ} (hf : Continuous f) {C ε : ℝ} (hC : ∀ r, |f r| ≤ C) (hε : 0 <
  ε) (hf0 : ∀ r, |r| < ε → f r = 0) : Tendsto (fun n : ℕ => n * ∫ ω, f (X 0 ω / B n) ∂P) atTop (𝓝 (∫
  r, f r ∂T.levyMeasure)) := by
  have h := tendsto_natCast_mul_integral_comp_sub_div hindep hident hT (a := B)
    (b := fun _ : ℕ => (0 : ℝ)) (by simpa only [sub_zero] using hconv) hf hC hε hf0
  simpa only [sub_zero, zero_div] using h
private noncomputable def normingTestFunction (r : ℝ) : ℝ := min (1 : ℝ) (max 0 (r - 1))

private theorem normingTestFunction_continuous : Continuous normingTestFunction := by
  unfold normingTestFunction; fun_prop

private theorem normingTestFunction_nonneg (r : ℝ) : 0 ≤ normingTestFunction r :=
  le_min zero_le_one (le_max_left 0 (r - 1))

private theorem normingTestFunction_abs_le_one (r : ℝ) : |normingTestFunction r| ≤ 1 := by
  rw [abs_of_nonneg (normingTestFunction_nonneg r)]; exact min_le_left _ _

private theorem normingTestFunction_eq_zero_of_le_one {r : ℝ} (hr : r ≤ 1) :
    normingTestFunction r = 0 := by
  dsimp only [normingTestFunction]
  rw [max_eq_left (by linarith), min_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]

private theorem normingTestFunction_eq_zero_of_abs_lt_one (r : ℝ) (hr : |r| < 1) :
    normingTestFunction r = 0 :=
  normingTestFunction_eq_zero_of_le_one (le_of_lt (abs_lt.mp hr).2)

private theorem normingTestFunction_pos_of_one_lt {r : ℝ} (hr : 1 < r) :
    0 < normingTestFunction r := by
  dsimp only [normingTestFunction]
  rw [max_eq_right (by linarith)]
  exact lt_min zero_lt_one (by linarith)

private theorem one_lt_of_normingTestFunction_ne_zero {r : ℝ}
    (hr : normingTestFunction r ≠ 0) : 1 < r := by
  by_contra hle
  exact hr (normingTestFunction_eq_zero_of_le_one (le_of_not_gt hle))

private theorem integral_normingTestFunction_levyMeasure_pos {α : ℝ} (hα : α ∈ Ioo 1 2) :
    0 < ∫ r, normingTestFunction r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure := by
  let T := spectrallyPositiveStableTriplet α hα
  have hT : HasLevyTriplet (stableMeasure α 1 (stableScale α) (stableLocation α)) T :=
    hasLevyTriplet_spectrallyPositiveStableTriplet hα
  have hmeas_fin : T.levyMeasure (Set.Ioi (1 : ℝ)) < ∞ := T.measure_Ioi_lt_top one_pos
  have hmeas_pos_real : 0 < T.levyMeasure.real (Set.Ioi (1 : ℝ)) := by
    have htail := hT.measureReal_levyMeasure_Ioi_of_stableMeasure (x := (1 : ℝ)) one_pos
    rw [htail]
    have hα0 : α ∈ Ioo 0 2 := ⟨by linarith [hα.1], hα.2⟩
    have hC : 0 < stableTailConstant α := stableTailConstant_pos hα0
    have hscale : 0 < (stableScale α : ℝ) := coe_stableScale_pos ⟨hα.1, hα.2.le⟩
    have hpow : 0 < ((stableScale α : ℝ) / 1) ^ α := by
      rw [div_one]; exact Real.rpow_pos_of_pos hscale α
    exact mul_pos (mul_pos hC (by norm_num)) hpow
  have hmeas_pos : 0 < T.levyMeasure (Set.Ioi (1 : ℝ)) :=
    pos_iff_ne_zero.2 ((measureReal_ne_zero_iff hmeas_fin.ne).1 hmeas_pos_real.ne')
  have hf_int : Integrable normingTestFunction T.levyMeasure := by
    have hf_ind : (Set.Ioi (1 : ℝ)).indicator normingTestFunction = normingTestFunction := by
      funext r; by_cases hr : r ∈ Set.Ioi (1 : ℝ)
      · rw [indicator_of_mem hr]
      · rw [indicator_of_notMem hr]
        exact (normingTestFunction_eq_zero_of_le_one (le_of_not_gt (by simpa using hr))).symm
    rw [← hf_ind]
    exact (integrable_indicator_iff measurableSet_Ioi).2 (IntegrableOn.of_bound hmeas_fin
      normingTestFunction_continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun r => by
        simpa only [Real.norm_eq_abs] using normingTestFunction_abs_le_one r))
  have hf_supp : Function.support normingTestFunction = Set.Ioi (1 : ℝ) := by
    ext r; simp only [Function.mem_support, Set.mem_Ioi]; constructor
    · intro hne; exact one_lt_of_normingTestFunction_ne_zero hne
    · intro hr
      exact (normingTestFunction_pos_of_one_lt hr).ne'
  exact (integral_pos_iff_support_of_nonneg normingTestFunction_nonneg hf_int).2
    (by rw [hf_supp]; exact hmeas_pos)

private theorem pos_norming_of_lower_bound_and_integral_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {m B : ℝ}
    (hlower : ∀ᵐ ω ∂P, m ≤ X 0 ω) (hBabs : |m| < |B|)
    (hint : 0 < ∫ ω, normingTestFunction (X 0 ω / B) ∂P) : 0 < B := by
  by_contra hnot
  have hBle : B ≤ 0 := le_of_not_gt hnot
  have hBne : B ≠ 0 := by
    intro hzero
    apply (ne_of_gt hint)
    have hzero_fun : (fun ω : Ω => normingTestFunction (X 0 ω / B)) = fun _ => 0 := by
      funext ω; rw [hzero, div_zero]
      exact normingTestFunction_eq_zero_of_le_one (by norm_num)
    rw [hzero_fun, integral_zero]
  have hBneg : B < 0 := lt_of_le_of_ne hBle hBne
  have hex : ∃ ω, m ≤ X 0 ω ∧ normingTestFunction (X 0 ω / B) ≠ 0 := by
    by_contra hnone
    have hzero_ae : ∀ᵐ ω ∂P, normingTestFunction (X 0 ω / B) = 0 := by
      filter_upwards [hlower] with ω hω
      by_contra hne
      exact hnone ⟨ω, hω, hne⟩
    exact (ne_of_gt hint) (integral_eq_zero_of_ae hzero_ae)
  obtain ⟨ω, hmω, hfne⟩ := hex
  have hratio_gt : 1 < X 0 ω / B := one_lt_of_normingTestFunction_ne_zero hfne
  have hXlt : X 0 ω < B := (one_lt_div_of_neg hBneg).1 hratio_gt
  have hm_lt_B : m < B := lt_of_le_of_lt hmω hXlt
  have hmneg : m < 0 := lt_of_lt_of_le hm_lt_B hBle
  have hcontr : |B| < |m| := by
    rw [abs_of_neg hBneg, abs_of_neg hmneg]; linarith
  linarith

/-- For i.i.d. summands bounded below, convergence of uncentered sums divided by `B n` to
`S₀(α, 1, s_α, m_α)` (`1 < α < 2`) forces `B n > 0` eventually. -/
theorem eventually_norming_pos_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {m : ℝ} (hlower : ∀ᵐ ω ∂P, m ≤ X 0 ω)
    {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ}
    (hconv : (letI : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
        (isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩).isProbabilityMeasure;
      TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
        (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α)))) :
    ∀ᶠ n : ℕ in atTop, 0 < B n := by
  -- Stage 1: pass to `TendstoInDistribution`.
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQindex : IsStableLawWithIndex α Q := by
    simpa only [Q] using isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  let : IsProbabilityMeasure Q := hQindex.isProbabilityMeasure
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) Q := by simpa only [Q] using hconv
  have hconv0 : TendstoInDistribution
      (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n) atTop id
      (fun _ : ℕ => P) Q := by simpa only [sub_zero] using hconvQ
  let T := spectrallyPositiveStableTriplet α hα
  have hT : HasLevyTriplet Q T := by
    simpa only [Q] using hasLevyTriplet_spectrallyPositiveStableTriplet hα
  -- Stage 2: the test function has positive integral against the Lévy measure.
  have hint_pos : 0 < ∫ r, normingTestFunction r ∂T.levyMeasure := by
    simpa only [T] using integral_normingTestFunction_levyMeasure_pos hα
  -- Stage 3: the scaled-root limit makes the sample integral positive in the limit.
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, normingTestFunction (X 0 ω / B n) ∂P) atTop
      (𝓝 (∫ r, normingTestFunction r ∂T.levyMeasure)) :=
    hindep.tendsto_natCast_mul_integral_comp_div hident hT hconvQ
      normingTestFunction_continuous normingTestFunction_abs_le_one one_pos
      normingTestFunction_eq_zero_of_abs_lt_one
  have hposlim : ∀ᶠ n : ℕ in atTop, 0 < ∫ ω, normingTestFunction (X 0 ω / B n) ∂P := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds hint_pos)] with n hn
    exact pos_of_mul_pos_right hn (Nat.cast_nonneg n)
  have habs : Tendsto (fun n : ℕ => |B n|) atTop atTop :=
    TauCeti.tendsto_abs_atTop_of_tendsto_norm_charFun_pow hQindex.not_isDegenerate
      (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv0)
  -- Stage 4: once `|B n| > |m|` and the sample integral is positive, `B n > 0`.
  filter_upwards [habs.eventually_gt_atTop |m|, hposlim] with n hBabs hintpos
  exact pos_norming_of_lower_bound_and_integral_pos hlower hBabs hintpos
end ProbabilityTheory.iIndepFun
