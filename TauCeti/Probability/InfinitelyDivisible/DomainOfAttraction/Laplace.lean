/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.Distributions.Stable.LevyMeasure.StableTriplet
public import TauCeti.Probability.InfinitelyDivisible.Laplace.Kernel
public import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
public import TauCeti.Analysis.SpecialFunctions.PlateauCutoff
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.TruncatedMoments
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Moments
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
public import TauCeti.Probability.Distributions.Stable.Classification
public import TauCeti.Probability.InfinitelyDivisible.ScaledRoot
public import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
public import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!
# Laplace asymptotics for normalized i.i.d. sums and the generating-function defect

Cutoff and truncation estimates and the fixed-scale Laplace expansion for normalized sums of
independent identically distributed real random variables in a stable domain of attraction.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- Continuity of the Laplace kernel in its second argument. -/
private theorem continuous_phiKernel (y : ℝ) : Continuous (phiKernel y) := by
  have h : phiKernel y = fun r : ℝ => Real.exp ((-y) * r) - 1 + y * r := by
    funext r; exact TauCeti.phiKernel_def y r
  rw [h]; fun_prop
/-- Convergence in distribution to a probability law from the bounded continuous test-function
integral hypothesis for normalized sums. Only a.e. measurability of the coordinates is assumed;
the law is arbitrary. -/
theorem tendstoInDistribution_of_forall_integral_boundedContinuous {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {B : ℕ → ℝ} (hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n) ∂P) atTop (𝓝 (∫ y, F y ∂Q))) :
    TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) Q := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto
    (ι := ℕ) (E := ℝ) (Ω := fun _ : ℕ => Ω) (Ω' := ℝ)
    (μ := fun _ : ℕ => P) (μ' := Q) (Z := id)
    (X := fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) (l := atTop)
    ℝ (fun n => by
      refine (Finset.aemeasurable_sum (Finset.range n) fun i _ => hX i).div_const
        (B n) |>.congr ?_
      filter_upwards with ω; simp [Finset.sum_apply]) aemeasurable_id).2 ?_
  intro F; simpa only [id_eq] using hconvF F
/-- A stable law and the inverse scaling of its triplet. -/
private theorem isStableLaw_and_hasLevyTriplet_map_inv_mul {α : ℝ} (hα : α ∈ Ioo 1 2) {c : ℝ}
    (hc : 0 < c) :
    IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) ∧
      IsProbabilityMeasure ((stableMeasure α 1 (stableScale α) (stableLocation α)).map
        fun x : ℝ => c⁻¹ * x) ∧
      IsStableLaw ((stableMeasure α 1 (stableScale α) (stableLocation α)).map
        fun x : ℝ => c⁻¹ * x) ∧
      HasLevyTriplet ((stableMeasure α 1 (stableScale α) (stableLocation α)).map
        fun x : ℝ => c⁻¹ * x)
        ((stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0) := by
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  let Qc := Q.map (fun x : ℝ => c⁻¹ * x)
  let Tc := (stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  have hαIoc : α ∈ Ioc (1 : ℝ) 2 := ⟨hα.1, hα.2.le⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  have hQcprob : IsProbabilityMeasure Qc := by
    rw [show Qc = Q.map (fun x : ℝ => c⁻¹ * x) from rfl]; infer_instance
  have hQstable : IsStableLaw Q :=
    (isStableLawWithIndex_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp)
      (stableScale_pos hαIoc) (stableLocation α)).isStableLaw
  have hQcstable : IsStableLaw Qc := by
    have h := hQstable.map_mul_add (a := c⁻¹) (by positivity) 0
    simpa only [Qc, add_zero] using h
  have hTc : HasLevyTriplet Qc Tc := by
    have h := (hasLevyTriplet_stableTriplet hα).map_mul_add (a := c⁻¹) (by positivity) 0
    simpa only [Qc, Tc, add_zero] using h
  exact ⟨hQprob, hQcprob, hQcstable, hTc⟩
end TauCeti.Probability
namespace ProbabilityTheory.iIndepFun
open TauCeti TauCeti.Probability
/-- **First truncated moment.** Under stable convergence of the normalized sums
`(∑ i < n, X i) / B n`, `n` times the truncated first moment
`E[Real.truncate (c * B n) (X 0) / B n]` converges to `c` times the drift of the scaled stable
triplet. -/
theorem tendsto_natCast_mul_integral_truncate_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ} (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
  (hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n) ∂P)
    atTop (𝓝 (∫ y, F y
  ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {c : ℝ} (hc : 0 < c) : Tendsto (fun n :
  ℕ ↦ n * ∫ ω, Real.truncate (c * B n) (X 0 ω) / B n ∂P) atTop (𝓝 (c * (((stableTriplet α
  hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).drift))) := by
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  let Qc := Q.map (fun x : ℝ => c⁻¹ * x)
  let Tc : LevyTriplet := (stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0
  obtain ⟨hQprob, hQcprob, hQcstable, hTc⟩ := isStableLaw_and_hasLevyTriplet_map_inv_mul hα hc
  have : IsProbabilityMeasure Q := hQprob
  have : IsProbabilityMeasure Qc := hQcprob
  have : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) := hQprob
  have hconvQ := tendstoInDistribution_of_forall_integral_boundedContinuous
    (fun i => (hident i).aemeasurable_fst) hconvF
  have hconv_c : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / (c * B n)) atTop
    id (fun _ => P) Qc := by
    simpa only [Qc, Q] using tendstoInDistribution_div_mul_of_pos hc hconvQ
  have hconv_c' : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / (c * B
    n)) atTop id (fun _ => P) Qc := by
    simpa using hconv_c
  have h := hindep.tendsto_natCast_mul_integral_truncate_sub_div (b := fun _ => (0 : ℝ))
    (a := fun n => c * B n) hident hQcstable hTc hconv_c'
  have hlim : Tendsto (fun n : ℕ ↦ (n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n)) atTop
    (𝓝 Tc.drift) := by
    refine h.congr' ?_
    filter_upwards [hB] with n hBn
    simp only [sub_zero, abs_of_pos (mul_pos hc hBn)]
  have hcpos : c ≠ 0 := hc.ne'
  have h2 := hlim.const_mul c
  refine h2.congr' ?_
  filter_upwards [hB] with n hBn
  have hBn' : (B n) ≠ 0 := hBn.ne'
  rw [integral_div]; field_simp [hcpos, hBn']
/-- **Second truncated moment.** Under stable convergence of the normalized sums
`(∑ i < n, X i) / B n`, `n` times the truncated second moment
`E[(Real.truncate (c * B n) (X 0) / B n) ^ 2]` converges to the integral of `r ^ 2` over `[-c, c]`
against the stable Lévy measure. -/
theorem tendsto_natCast_mul_secondMoment_truncate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ} (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
  (hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n) ∂P)
    atTop (𝓝 (∫ y, F y
  ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {c : ℝ} (hc : 0 < c) : Tendsto (fun n :
  ℕ ↦ n * ∫ ω, (Real.truncate (c * B n) (X 0 ω) / B n) ^ 2 ∂P) atTop (𝓝 (∫ r in Icc (-c) c, r ^ 2
  ∂(stableTriplet α hα).levyMeasure)) := by
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  let Qc := Q.map (fun x : ℝ => c⁻¹ * x)
  let Tc : LevyTriplet := (stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0
  obtain ⟨hQprob, hQcprob, hQcstable, hTc⟩ := isStableLaw_and_hasLevyTriplet_map_inv_mul hα hc
  have : IsProbabilityMeasure Q := hQprob
  have : IsProbabilityMeasure Qc := hQcprob
  have : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) := hQprob
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hconvQ := tendstoInDistribution_of_forall_integral_boundedContinuous
    (fun i => (hident i).aemeasurable_fst) hconvF
  have hconv_c : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / (c * B n)) atTop
    id (fun _ => P) Qc := by
    simpa only [Qc, Q] using tendstoInDistribution_div_mul_of_pos hc hconvQ
  have hconv_c' : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / (c * B
    n)) atTop id (fun _ => P) Qc := by
    simpa using hconv_c
  have hmean : Tendsto (fun n : ℕ => (n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n))
    atTop (𝓝 Tc.drift) := by
    have hraw := tendsto_natCast_mul_integral_truncate_div hindep hident hα hB hconvF hc
    have hraw' := hraw.const_mul (1 / c)
    have hlim : (1 / c) * (c * (((stableTriplet α hα).mapAffine
        (ne_of_gt (inv_pos.mpr hc)) 0).drift)) = Tc.drift := by
      dsimp only [Tc]; field_simp [hc.ne']
    rw [hlim] at hraw'
    refine hraw'.congr' ?_
    filter_upwards [hB] with n hBn
    have hBn' : (B n) ≠ 0 := hBn.ne'
    rw [integral_div]
    field_simp [hc.ne', hBn']
  have hvar : Tendsto (fun n : ℕ => n * Var[fun ω => Real.truncate (c * B n) (X 0 ω); P] / (c * B n)
    ^ 2) atTop (𝓝 Tc.truncVar) := by
    have h := hindep.tendsto_natCast_mul_variance_truncate_div_sq (b := fun _ => (0 : ℝ))
      (a := fun n => c * B n) hident hQcstable hTc hconv_c'
    refine h.congr' ?_
    filter_upwards [hB] with n hBn
    simp only [abs_of_pos (mul_pos hc hBn)]
  have hmean_lim : Tendsto (fun n : ℕ => ((n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n))
    ^ 2 / n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (((n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n)) ^
      2) / n) atTop (𝓝 0) := by
      have hsq := (hmean.pow 2).div_atTop tendsto_natCast_atTop_atTop
      simpa using hsq
    exact h2
  have hcTc : c ^ 2 * Tc.truncVar = ∫ r in Icc (-c) c, r ^ 2 ∂(stableTriplet α hα).levyMeasure := by
    have h := stableTriplet_scale_truncVar_eq hα hc
    dsimp only [Tc]
    rw [h]; field_simp [hc.ne']
  have hlim0 : Tendsto (fun n : ℕ => c ^ 2 * (n * Var[fun ω => Real.truncate (c * B n) (X 0 ω); P] /
    (c * B n) ^ 2 + ((n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n)) ^ 2 / n)) atTop (𝓝
    (c ^ 2 * Tc.truncVar)) := by
    simpa only [add_zero] using (hvar.add hmean_lim).const_mul (c ^ 2)
  have hlim : Tendsto (fun n : ℕ => c ^ 2 * (n * Var[fun ω => Real.truncate (c * B n) (X 0 ω); P] /
    (c * B n) ^ 2 + ((n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n)) ^ 2 / n)) atTop (𝓝
    (∫ r in Icc (-c) c, r ^ 2 ∂(stableTriplet α hα).levyMeasure)) := by
    rw [← hcTc]; exact hlim0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hB] with n hn hBn; have hnR : (0 : ℝ) <
    n := Nat.cast_pos.mpr hn
  have hY : MemLp (fun ω => Real.truncate (c * B n) (X 0 ω)) 2 P :=
    hX.memLp_truncate_comp (c * B n) 2
  have hvar_eq : Var[fun ω => Real.truncate (c * B n) (X 0 ω); P] = (∫ ω, (Real.truncate (c * B n)
    (X 0 ω)) ^ 2 ∂P) - (∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) ^ 2 := by
    rw [variance_eq_sub hY, Pi.pow_def]
  have hint_sq : ∫ ω, (Real.truncate (c * B n) (X 0 ω) / B n) ^ 2 ∂P = (∫ ω, (Real.truncate (c * B
    n) (X 0 ω)) ^ 2 ∂P) / (B n) ^ 2 := by
    have hfun : (fun ω => (Real.truncate (c * B n) (X 0 ω) / B n) ^ 2) = fun ω => (Real.truncate (c
      * B n) (X 0 ω)) ^ 2 * (B n)⁻¹ ^ 2 := by
      funext ω; field_simp [hBn.ne']
    rw [hfun, integral_mul_const]; field_simp [hBn.ne']
  rw [hvar_eq, hint_sq]; field_simp [hBn.ne', hnR.ne', hc.ne']; ring
end ProbabilityTheory.iIndepFun
namespace TauCeti.Probability
/-- The product of the Laplace kernel and the cutoff is bounded. -/
private theorem phiKernel_cutoff_bounded {y δ M : ℝ} :
    ∃ C : ℝ, ∀ r : ℝ, |phiKernel y r * cutoff δ M r| ≤ C := by
  let f : ℝ → ℝ := fun r => |phiKernel y r * cutoff δ M r|
  have hcont : Continuous f := by
    have hphi : Continuous fun r : ℝ => phiKernel y r := continuous_phiKernel y
    exact (hphi.mul (continuous_cutoff δ M)).abs
  have hsupp : Function.support f ⊆ Set.Icc (-(|M + 1|)) |M + 1| := by
    intro r hr
    by_contra hnot
    have hmem : r < -|M + 1| ∨ |M + 1| < r := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using hnot
    have hfar : M + 1 ≤ |r| := by
      rcases hmem with hlt | hgt
      · have hrneg : r ≤ 0 := by linarith [abs_nonneg (M + 1)]
        rw [abs_of_nonpos hrneg]
        linarith [le_abs_self (M + 1)]
      · have hrpos : 0 < r := by linarith [abs_nonneg (M + 1)]
        rw [abs_of_pos hrpos]
        linarith [le_abs_self (M + 1)]
    exact hr (by simp [f, cutoff_eq_zero_far hfar])
  have hcs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  exact ⟨C, fun r => by simpa [f, Real.norm_eq_abs] using hC r⟩
end TauCeti.Probability
namespace ProbabilityTheory.iIndepFun
open TauCeti TauCeti.Probability
/-- Cutoff-regularized Laplace integrals converge to the corresponding Lévy-measure integral. -/
private theorem tendsto_natCast_mul_integral_phiKernel_mul_cutoff {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {α : ℝ}
  (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ}
  (hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n) ∂P)
    atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {y : ℝ}
  {δ M : ℝ} (hδ : 0 < δ) : Tendsto (fun n : ℕ => n * ∫ ω, phiKernel y (X 0 ω / B n) *
    cutoff δ M (X 0 ω / B n) ∂P) atTop
    (𝓝 (∫ r, phiKernel y r * cutoff δ M r ∂(stableTriplet α hα).levyMeasure)) := by
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  let T := stableTriplet α hα
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id (fun
    _ => P) Q := by
    have : IsProbabilityMeasure Q := hQprob
    simpa only [Q] using tendstoInDistribution_of_forall_integral_boundedContinuous
      (fun i => (hident i).aemeasurable_fst) hconvF
  have hT := hasLevyTriplet_stableTriplet hα
  let ρ : ℕ → Measure ℝ := fun n =>
    (P.map (X 0)).map fun x => (x - (0 : ℝ) / n) / B n
  have hconv_zero : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
    atTop id (fun _ => P) Q := by
    simpa using hconv
  have hrows := (hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident (ν := Q) (a := B) (b
    := fun _ => (0 : ℝ))).1 hconv_zero
  have hρprob (n : ℕ) : IsProbabilityMeasure (ρ n) := by unfold ρ; infer_instance
  have hav : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0∞) • ρ n) T.levyMeasure :=
    hrows.tendstoAwayFromZero_of_iid tendsto_id hT
  let f : ℝ → ℝ := fun r => phiKernel y r * cutoff δ M r
  have hcont : Continuous f := by
    have hphi : Continuous fun r : ℝ => phiKernel y r := continuous_phiKernel y
    exact hphi.mul (continuous_cutoff δ M)
  obtain ⟨C, hC⟩ := phiKernel_cutoff_bounded (y := y) (δ := δ) (M := M)
  have hvan : ∀ r, |r| < δ / 2 → f r = 0 := by intro r hr; simp [f, cutoff_eq_zero_near hδ hr]
  have hfin := hav.tendsto_integral (f := f) hcont hC (half_pos hδ) hvan
  have hmap : Tendsto (fun n : ℕ => n * ∫ ω, f (X 0 ω / B n) ∂P) atTop (𝓝 (∫ r, f r ∂T.levyMeasure))
    := by
    refine hfin.congr' ?_
    filter_upwards with n; rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]; congr 1
    have hint_eq : (∫ r, f r ∂ρ n) = ∫ ω, f (X 0 ω / B n) ∂P := by
      rw [show ρ n = (P.map (X 0)).map (fun x : ℝ => (x - (0 : ℝ) / n) / B n) from rfl]; rw
        [integral_map (by fun_prop : Measurable fun x : ℝ => (x - (0 : ℝ) / n) / B n).aemeasurable
        hcont.measurable.aestronglyMeasurable]; rw [integral_map hX]
      · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp [div_eq_mul_inv]
      · exact (hcont.measurable.comp (by fun_prop : Measurable fun x : ℝ => (x - (0 : ℝ) / n) / B
        n)).aestronglyMeasurable
    rw [hint_eq]
  simpa only [f] using hmap
end ProbabilityTheory.iIndepFun
namespace TauCeti.Probability
private theorem phi_integrable_components {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (TauCeti.levyLaplaceIntegrand y) (stableTriplet α hα).levyMeasure ∧
      Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r))
        (stableTriplet α hα).levyMeasure := by
  refine ⟨?_, ?_⟩
  · rcases hy.eq_or_lt with rfl | hypos
    · have hzero : Integrable (fun _ : ℝ => (0 : ℝ)) (stableTriplet α hα).levyMeasure :=
        integrable_zero ℝ ℝ (stableTriplet α hα).levyMeasure
      refine hzero.congr (Eventually.of_forall fun r => ?_)
      simp [TauCeti.levyLaplaceIntegrand_def]
    · exact (stableTriplet α hα).integrable_levyLaplaceIntegrand (stableTriplet_ae_nonneg hα)
        hypos.le
  · exact (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_id_stableTriplet_Ioi_one hα)
private theorem phiKernel_ae_eq_levyLaplaceIntegrand {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} :
    (fun r : ℝ => phiKernel y r) =ᵐ[(stableTriplet α hα).levyMeasure]
      fun r => TauCeti.levyLaplaceIntegrand y r +
        y * ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) := by
  filter_upwards [stableTriplet_ae_nonneg hα] with r hr
  by_cases hr1 : r ≤ 1
  · have htr : Real.truncate 1 r = r := by
      rw [Real.truncate_of_abs_le (by rwa [abs_of_nonneg hr])]
    have hnot : r ∉ Ioi (1 : ℝ) := not_lt.mpr hr1
    simp only [TauCeti.phiKernel_def, TauCeti.levyLaplaceIntegrand_def, htr,
      indicator_of_notMem hnot, mul_zero, add_zero]
  · have hrgt : 1 < r := lt_of_not_ge hr1
    have htr : Real.truncate 1 r = 0 := by
      rw [Real.truncate_of_lt_abs (by rwa [abs_of_nonneg hr])]
    simp only [TauCeti.phiKernel_def, TauCeti.levyLaplaceIntegrand_def, htr, mul_zero, add_zero,
      indicator_of_mem (mem_Ioi.mpr hrgt)]
/-- The integral of the Laplace kernel against the stable Lévy measure is `y ^ α`. -/
theorem integral_phiKernel_stableTriplet_eq {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 ≤ y) :
    (∫ r, phiKernel y r ∂(stableTriplet α hα).levyMeasure) = y ^ α := by
  let T := stableTriplet α hα
  have hdrift : T.drift = -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure := stableTriplet_drift_eq hα
  obtain ⟨hLK, hI⟩ := phi_integrable_components hα hy
  have hae := phiKernel_ae_eq_levyLaplaceIntegrand (y := y) hα
  rw [integral_congr_ae hae, integral_add hLK (hI.const_mul y), integral_const_mul,
    integral_indicator measurableSet_Ioi]
  have htl := stableTriplet_logLaplace hα hy
  have hlog : TauCeti.tripletLogLaplace T y = -T.drift * y + ∫ r, TauCeti.levyLaplaceIntegrand y r
    ∂T.levyMeasure := by
    rw [TauCeti.tripletLogLaplace_def, stableTriplet_gaussVar, NNReal.coe_zero, zero_mul, zero_div,
      add_zero]
  rw [hlog] at htl
  have hdr : T.drift = -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure := hdrift
  rw [hdr] at htl; linarith
private theorem phi_far_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) (hX0int : Integrable (X 0) P) (hmean : ∫ ω, X 0 ω ∂P = 0) (hlower : ∀ᵐ ω ∂P, -1 ≤ X
  0 ω) {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ}
  (hB : ∀ᶠ n : ℕ in atTop, 0 < B n) (hBtop : Tendsto B atTop
  atTop) (hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n)
  ∂P) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {M : ℝ}
  (hM1 : 1 < M) : Tendsto (fun n : ℕ => n * ∫ ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ =>
  (1 : ℝ)) (X 0 ω / B n)) ∂P) atTop (𝓝 (-(M * (scaledStableTriplet α hα M).drift))) := by
  have hMpos : 0 < M := lt_trans zero_lt_one hM1
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hB1 : ∀ᶠ n : ℕ in atTop, 1 ≤ B n := hBtop.eventually (eventually_ge_atTop 1)
  have htruncM := ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_truncate_div hindep
    hident hα hB hconvF hMpos
  have hmeanEq : M * (((stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hMpos)) 0).drift) = M *
    (scaledStableTriplet α hα M).drift := by
    rw [scaledStableTriplet_eq hα hMpos.ne']
  have htrunc' : Tendsto (fun n : ℕ => n * ∫ ω, Real.truncate (M * B n) (X 0 ω) / B n ∂P) atTop (𝓝
    (M * (scaledStableTriplet α hα M).drift)) := by
    rw [← hmeanEq]; exact htruncM
  refine htrunc'.neg.congr' ?_
  filter_upwards [hB1] with n hn
  have hBpos : 0 < B n := lt_of_lt_of_le zero_lt_one hn
  have hRint : Integrable (fun ω : Ω => X 0 ω / B n) P :=
    hX0int.div_const _
  have htrunc_int : Integrable (fun ω : Ω => Real.truncate (M * B n) (X 0 ω) / B n) P :=
    ((hX.memLp_truncate_comp (M * B n) 2).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).div_const _
  have hae : (fun ω : Ω => (X 0 ω / B n) * (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) =ᵐ[P]
    fun ω : Ω => X 0 ω / B n - Real.truncate (M * B n) (X 0 ω) / B n := by
    filter_upwards [hlower] with ω hlow
    have hRlow : -M ≤ X 0 ω / B n := by
      have h2 : -1 / B n ≤ X 0 ω / B n :=
        div_le_div_of_nonneg_right hlow hBpos.le
      have h3 : 1 / B n ≤ 1 := by rw [div_le_one hBpos]; exact hn
      have h4 : -1 ≤ (-1) / B n := by rw [neg_div]; linarith [h3]
      linarith [hM1, h2, h4]
    by_cases hgt : M < X 0 ω / B n
    · have hXeq : (X 0 ω / B n) * B n = X 0 ω := by
        field_simp [hBpos.ne']
      have hXpos : 0 < X 0 ω := by
        have hq : 0 < X 0 ω / B n := lt_trans hMpos hgt
        have hm := mul_pos hq hBpos
        rwa [hXeq] at hm
      have htr0 : Real.truncate (M * B n) (X 0 ω) = 0 := by
        apply Real.truncate_of_lt_abs
        rw [abs_of_pos hXpos]; have hm := mul_lt_mul_of_pos_right hgt hBpos; rwa [hXeq] at hm
      rw [indicator_of_mem (mem_Ioi.mpr hgt), htr0]; simp
    · have hle : X 0 ω / B n ≤ M := le_of_not_gt hgt
      have htrX : Real.truncate (M * B n) (X 0 ω) = X 0 ω := by
        apply Real.truncate_of_abs_le
        have hRabs : |X 0 ω / B n| ≤ M := abs_le.mpr ⟨hRlow, hle⟩
        calc |X 0 ω| = |(X 0 ω / B n) * B n| := by
              field_simp [hBpos.ne']
          _ = |X 0 ω / B n| * B n := by rw [abs_mul, abs_of_pos hBpos]
          _ ≤ M * B n := mul_le_mul_of_nonneg_right hRabs hBpos.le
      rw [indicator_of_notMem (by simpa [mem_Ioi] using hgt), htrX]; simp
  have hval : (∫ ω : Ω, (X 0 ω / B n) * (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n) ∂P) = -∫
    ω : Ω, Real.truncate (M * B n) (X 0 ω) / B n ∂P := by
    rw [integral_congr_ae hae, integral_sub hRint htrunc_int]
    have hRzero : (∫ ω : Ω, X 0 ω / B n ∂P) = 0 := by rw [integral_div, hmean, zero_div]
    rw [hRzero, zero_sub]
  rw [hval]; ring
private theorem phiKernel_cutoff_error_le {y δ M r : ℝ} (hy : 0 < y) (hδpos : 0 < δ)
    (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ : y * δ ≤ 1) (hrlow : -M ≤ r) :
    |phiKernel y r - phiKernel y r * cutoff δ M r| ≤
      y ^ 2 * ((Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2) r) +
        y * ((Ioi M).indicator (fun r : ℝ => r) r) := by
  let Nδ : ℝ → ℝ := (Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2)
  let Ftail : ℝ → ℝ := (Ioi M).indicator (fun r : ℝ => r)
  -- Fold the two indicator abbreviations into the goal.
  change |phiKernel y r - phiKernel y r * cutoff δ M r| ≤ y ^ 2 * Nδ r + y * Ftail r
  have hfact : phiKernel y r - phiKernel y r * cutoff δ M r =
      phiKernel y r * (1 - cutoff δ M r) := by ring
  by_cases hnear : |r| ≤ δ
  · have hyR : |(-y) * r| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hy]
      calc y * |r| ≤ y * δ := mul_le_mul_of_nonneg_left hnear hy.le
        _ ≤ 1 := hyδ
    have hphi : |phiKernel y r| ≤ y ^ 2 * r ^ 2 := by
      simpa only [TauCeti.phiKernel_def] using abs_exp_neg_mul_sub_one_add_le hyR
    have hN : Nδ r = r ^ 2 := by
      unfold Nδ
      have hmem : r ∈ Icc (-δ) δ := abs_le.mp hnear
      rw [indicator_of_mem hmem]
    have hF0 : Ftail r = 0 := by
      unfold Ftail
      have hnot : r ∉ Ioi M := by
        simp only [mem_Ioi, not_lt]
        have hδM : δ ≤ M := by linarith [hδ1, hM1]
        linarith [le_abs_self r, hnear, hδM]
      rw [indicator_of_notMem hnot]
    have hcabs : |1 - cutoff δ M r| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (cutoff_le_one δ M r))]; linarith [cutoff_nonneg δ M r]
    rw [hfact, abs_mul, hN, hF0, mul_zero, add_zero]
    have hmul := mul_le_mul hphi hcabs (abs_nonneg (1 - cutoff δ M r))
      (mul_nonneg (sq_nonneg y) (sq_nonneg r))
    simpa only [mul_one] using hmul
  · have hδle : δ < |r| := lt_of_not_ge hnear
    by_cases hmid : |r| ≤ M
    · have hc1 : cutoff δ M r = 1 := cutoff_eq_one_mid hδpos hδle.le hmid
      have hN0 : Nδ r = 0 := by
        unfold Nδ
        have hnot : r ∉ Icc (-δ) δ := fun hmem => hnear (abs_le.mpr ⟨hmem.1, hmem.2⟩)
        rw [indicator_of_notMem hnot]
      have hF0 : Ftail r = 0 := by
        unfold Ftail
        have hnot : r ∉ Ioi M := by simp only [mem_Ioi, not_lt]; linarith [hmid, le_abs_self r]
        rw [indicator_of_notMem hnot]
      rw [hc1, mul_one, sub_self, abs_zero, hN0, hF0, mul_zero, mul_zero, add_zero]
    · have hfarM : M < |r| := lt_of_not_ge hmid
      have hrpos : 0 < r := by
        by_contra hnot
        have hle : r ≤ 0 := le_of_not_gt hnot
        rw [abs_of_nonpos hle] at hfarM; linarith [hM1, hrlow]
      have hF : Ftail r = r := by
        unfold Ftail; rw [indicator_of_mem (mem_Ioi.mpr (by rwa [abs_of_pos hrpos] at hfarM))]
      have hN0 : Nδ r = 0 := by
        unfold Nδ
        have hnot : r ∉ Icc (-δ) δ := by
          intro hmem; have habs := abs_le.mpr ⟨hmem.1, hmem.2⟩; linarith [hδ1, hM1, hfarM]
        rw [indicator_of_notMem hnot]
      have hphi_nonneg : 0 ≤ phiKernel y r := by
        rw [TauCeti.phiKernel_def]
        have harg : (-y) * r = -(y * r) := by ring
        rw [harg]; linarith [Real.one_sub_le_exp_neg (y * r)]
      have hphi_le : phiKernel y r ≤ y * r := by
        rw [TauCeti.phiKernel_def]
        have harg : (-y) * r = -(y * r) := by ring
        rw [harg]; have hexp : Real.exp (-(y * r)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hy, hrpos])
        linarith
      have hcabs : |1 - cutoff δ M r| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (cutoff_le_one δ M r))]; linarith [cutoff_nonneg δ M r]
      rw [hfact, abs_mul, hN0, hF]; simp only [mul_zero, zero_add]
      rw [abs_of_nonneg hphi_nonneg]
      have hmul := mul_le_mul hphi_le hcabs (abs_nonneg _) (mul_nonneg hy.le hrpos.le)
      nlinarith [hmul]
private theorem phi_T_point_bound {α : ℝ} (hα : α ∈ Ioo 1 2) {y δ M : ℝ} (hy : 0 < y) (hδpos : 0 <
  δ) (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ : y * δ ≤ 1) : ∀ᵐ r ∂(stableTriplet α
  hα).levyMeasure, |phiKernel y r - phiKernel y r * cutoff δ M r| ≤ y ^ 2 * ((Icc (-δ) δ).indicator
  (fun r : ℝ => r ^ 2) r) + y * ((Ioi M).indicator (fun r : ℝ => r) r) := by
  filter_upwards [stableTriplet_ae_nonneg hα] with r hr
  exact phiKernel_cutoff_error_le hy hδpos hδ1 hM1 hyδ (by linarith [hM1])
private theorem phi_P_point_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → ℝ} {B : ℕ → ℝ} (hlower : ∀ᵐ ω ∂P, -1
  ≤ X 0 ω) {y δ M : ℝ} (hy : 0 < y) (hδpos : 0 < δ) (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ
  : y * δ ≤ 1) {n : ℕ} (hn : 1 ≤ B n) : ∀ᵐ ω ∂P, |phiKernel y (X 0 ω / B n) - phiKernel y (X 0 ω / B
  n) * cutoff δ M (X 0 ω / B n)| ≤ y ^ 2 * (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 + y * ((X 0 ω
  / B n) * (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) := by
  filter_upwards [hlower] with ω hlow
  have hBpos : 0 < B n := lt_of_lt_of_le zero_lt_one hn
  have hRlow : -M ≤ X 0 ω / B n := by
    have h2 : (-1) / B n ≤ X 0 ω / B n :=
      div_le_div_of_nonneg_right hlow hBpos.le
    have h3 : 1 / B n ≤ 1 := by rw [div_le_one hBpos]; exact hn
    have h4 : -1 ≤ (-1) / B n := by rw [neg_div]; linarith [h3]
    linarith [hM1, h2, h4]
  have hscalar := phiKernel_cutoff_error_le hy hδpos hδ1 hM1 hyδ hRlow
  have htrunc : Real.truncate (δ * B n) (X 0 ω) / B n =
      Real.truncate δ (X 0 ω / B n) := by
    have hX : X 0 ω = B n * (X 0 ω / B n) := by field_simp [hBpos.ne']
    rw [hX, Real.truncate_mul, abs_of_pos hBpos,
      show δ * B n / B n = δ by field_simp [hBpos.ne']]
    field_simp [hBpos.ne']
  have hnear_eq : ((Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2) (X 0 ω / B n)) =
      (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 := by
    rw [htrunc, Real.truncate_def]
    by_cases hmem : X 0 ω / B n ∈ Icc (-δ) δ <;> simp [hmem]
  have hfar_eq : ((Ioi M).indicator (fun r : ℝ => r) (X 0 ω / B n)) =
      (X 0 ω / B n) * ((Ioi M).indicator (fun _ : ℝ => (1 : ℝ)) (X 0 ω / B n)) := by
    by_cases hmem : X 0 ω / B n ∈ Ioi M <;> simp [hmem]
  simpa only [hnear_eq, hfar_eq] using hscalar
/-- The Laplace kernel is integrable against the stable Lévy measure. -/
theorem integrable_phiKernel_stableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun r : ℝ => phiKernel y r) (stableTriplet α hα).levyMeasure := by
  obtain ⟨hLK, hI⟩ := phi_integrable_components hα hy
  exact (hLK.add (hI.const_mul y)).congr (phiKernel_ae_eq_levyLaplaceIntegrand (y := y) hα).symm
private theorem phi_T_int_bound {α : ℝ} (hα : α ∈ Ioo 1 2) {y δ M : ℝ} (hy : 0 < y) (hδpos : 0 < δ)
  (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ : y * δ ≤ 1) : |(∫ r : ℝ, phiKernel y r
  ∂(stableTriplet α hα).levyMeasure) - ∫ r : ℝ, phiKernel y r * cutoff δ M r ∂(stableTriplet α
  hα).levyMeasure| ≤ y ^ 2 * (∫ r in Icc (-δ) δ, r ^ 2 ∂(stableTriplet α hα).levyMeasure) + y * (∫ r
  in Ioi M, r ∂(stableTriplet α hα).levyMeasure) := by
  let T := stableTriplet α hα
  let Nδ : ℝ → ℝ := (Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2)
  let Ftail : ℝ → ℝ := (Ioi M).indicator (fun r : ℝ => r)
  have hφ_cont : Continuous (phiKernel y) := continuous_phiKernel y
  have hφ_int : Integrable (phiKernel y) T.levyMeasure := by
    have h := integrable_phiKernel_stableTriplet hα hy.le
    simpa only [T] using h
  obtain ⟨Cval, hcut_bound⟩ := phiKernel_cutoff_bounded (y := y) (δ := δ) (M := M)
  have hf_int : Integrable (fun r => phiKernel y r * cutoff δ M r) T.levyMeasure := by
    refine T.integrable_of_norm_le (C := Cval)
      ((hφ_cont.mul (continuous_cutoff δ M)).measurable.aestronglyMeasurable)
      (ae_of_all _ fun r => ?_) ?_
    · simpa [Real.norm_eq_abs] using hcut_bound r
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδpos)] with r hr
      have habs : |r| < δ / 2 := by simpa [Real.dist_eq] using hr
      simp [cutoff_eq_zero_near hδpos habs]
  have hN_int : Integrable Nδ T.levyMeasure := by
    have hbase : IntegrableOn (fun r : ℝ => r ^ 2) (Icc (-1 : ℝ) 1) T.levyMeasure :=
      (integrable_indicator_iff measurableSet_Icc).1 T.integrable_indicator_sq
    have hsub : IntegrableOn (fun r : ℝ => r ^ 2) (Icc (-δ) δ) T.levyMeasure :=
      hbase.mono_set (Icc_subset_Icc (by linarith : (-1 : ℝ) ≤ -δ) hδ1)
    exact (integrable_indicator_iff measurableSet_Icc).2 hsub
  have hFtail_int : Integrable Ftail T.levyMeasure := by
    have hI : IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure :=
      integrableOn_id_stableTriplet_Ioi_one hα
    have hsub : IntegrableOn (fun r : ℝ => r) (Ioi M) T.levyMeasure :=
      hI.mono_set (Ioi_subset_Ioi (le_of_lt hM1))
    exact (integrable_indicator_iff measurableSet_Ioi).2 hsub
  have hT_point : ∀ᵐ r ∂T.levyMeasure,
      |phiKernel y r - phiKernel y r * cutoff δ M r| ≤ y ^ 2 * Nδ r + y * Ftail r := by
    have h := phi_T_point_bound hα hy hδpos hδ1 hM1 hyδ
    simpa only [T, Nδ, Ftail] using h
  have hN_eq : (∫ r, Nδ r ∂T.levyMeasure) = (∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure) := by
    simpa only [Nδ] using integral_indicator (μ := T.levyMeasure) (f := fun r : ℝ => r ^ 2)
      measurableSet_Icc
  have hF_eq : (∫ r, Ftail r ∂T.levyMeasure) = (∫ r in Ioi M, r ∂T.levyMeasure) := by
    simpa only [Ftail] using integral_indicator (μ := T.levyMeasure) (f := fun r : ℝ => r)
      measurableSet_Ioi
  have hrhs : Integrable (fun r => y ^ 2 * Nδ r + y * Ftail r) T.levyMeasure :=
    (hN_int.const_mul (y ^ 2)).add (hFtail_int.const_mul y)
  rw [← integral_sub hφ_int hf_int]
  have hle := norm_integral_le_of_norm_le
    (f := fun r => phiKernel y r - phiKernel y r * cutoff δ M r) hrhs (by
      filter_upwards [hT_point] with r hr
      simpa only [Real.norm_eq_abs] using hr)
  rw [integral_add (hN_int.const_mul (y ^ 2)) (hFtail_int.const_mul y), integral_const_mul,
    integral_const_mul, hN_eq, hF_eq] at hle
  simpa only [Real.norm_eq_abs] using hle
private theorem phi_P_abs_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX0int : Integrable (X 0) P)
  (hlower : ∀ᵐ ω ∂P, -1 ≤ X 0 ω) {B : ℕ → ℝ} {y δ M : ℝ} (hy : 0 < y) (hδpos
  : 0 < δ) (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ : y * δ ≤ 1) {n : ℕ} (hn : 1 ≤ B n) :
  |(∫ ω : Ω, phiKernel y (X 0 ω / B n) ∂P) - ∫ ω : Ω, phiKernel y (X 0 ω / B n) * cutoff δ M (X 0 ω
  / B n) ∂P| ≤ y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) + y * (∫ ω : Ω, (X
  0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P) := by
  have hX : AEMeasurable (X 0) P := hX0int.aemeasurable
  have hBpos : 0 < B n := lt_of_lt_of_le zero_lt_one hn
  have hφ_cont : Continuous (phiKernel y) := continuous_phiKernel y
  obtain ⟨Cval, hcut_bound⟩ := phiKernel_cutoff_bounded (y := y) (δ := δ) (M := M)
  have hR_int : Integrable (fun ω : Ω => X 0 ω / B n) P :=
    hX0int.div_const _
  have hφR_int : Integrable (fun ω : Ω => phiKernel y (X 0 ω / B n)) P :=
    hX0int.phiKernel_comp hlower hBpos hy
  have hfR_int :
      Integrable (fun ω : Ω => phiKernel y (X 0 ω / B n) * cutoff δ M (X 0 ω / B n)) P := by
    refine Integrable.of_bound (C := Cval) ?_ (ae_of_all _ fun ω => ?_)
    · exact (((hφ_cont.mul (continuous_cutoff δ M)).measurable.comp_aemeasurable (hX.div_const (B
      n))).aestronglyMeasurable)
    · simpa [Real.norm_eq_abs] using hcut_bound (X 0 ω / B n)
  have hnearR_int : Integrable (fun ω : Ω => (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2) P :=
    ((hX.memLp_truncate_comp (δ * B n) 2).mul_const (B n)⁻¹).integrable_sq
  have hfarR_int : Integrable (fun ω : Ω => (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1
    : ℝ)) (X 0 ω / B n))) P := by
    have hset : NullMeasurableSet ((fun ω : Ω => X 0 ω / B n) ⁻¹' Ioi M) P :=
      (hX.div_const (B n)).nullMeasurableSet_preimage measurableSet_Ioi
    refine (hR_int.indicator₀ hset).congr (Eventually.of_forall fun ω => ?_)
    by_cases hmem : X 0 ω / B n ∈ Ioi M <;> simp [hmem]
  have hP_point_ae := phi_P_point_bound (X := X) (B := B) hlower hy hδpos hδ1 hM1 hyδ hn
  have hrhs : Integrable (fun ω : Ω => y ^ 2 * (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 + y * ((X
    0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)))) P :=
    (hnearR_int.const_mul (y ^ 2)).add (hfarR_int.const_mul y)
  rw [← integral_sub hφR_int hfR_int]
  have hle := norm_integral_le_of_norm_le
    (f := fun ω => phiKernel y (X 0 ω / B n) - phiKernel y (X 0 ω / B n) * cutoff δ M (X 0 ω / B n))
    hrhs (by
      filter_upwards [hP_point_ae] with ω hω
      simpa only [Real.norm_eq_abs] using hω)
  rw [integral_add (hnearR_int.const_mul (y ^ 2)) (hfarR_int.const_mul y),
    integral_const_mul, integral_const_mul] at hle
  simpa only [Real.norm_eq_abs] using hle
private theorem phi_exists_good_parameters {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 < y) {ε : ℝ}
  (hε : 0 < ε) : ∃ δ M : ℝ, 0 < δ ∧ y * δ ≤ 1 ∧ δ ≤ 1 ∧ 1 < M ∧ 2 * y ^ 2 * (∫ r in Icc (-δ) δ, r ^
  2 ∂(stableTriplet α hα).levyMeasure) < ε / 8 ∧ y * (|(-(M * (scaledStableTriplet α hα M).drift))|
  + (∫ r in Ioi M, r ∂(stableTriplet α hα).levyMeasure)) < ε / 8 := by
  let T := stableTriplet α hα
  let L2 : ℝ → ℝ := fun δ => ∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure
  let Ltail : ℝ → ℝ := fun M => ∫ r in Ioi M, r ∂T.levyMeasure
  let Lmean : ℝ → ℝ := fun M => -(M * (scaledStableTriplet α hα M).drift)
  have hsec_zero := tendsto_integral_sq_stableTriplet_Icc_zero hα
  have htail_zero : Tendsto (fun M : ℝ => ∫ r in Ioi M, r ∂T.levyMeasure) atTop (𝓝 0) := by
    have h := tendsto_integral_Ioi_zero (μ := T.levyMeasure) (f := fun r : ℝ => r) tendsto_id
    simpa only [id_eq, T] using h
  have hscale_zero := tendsto_mul_scaledStableTriplet_drift_zero hα
  have hL2lim : Tendsto (fun δ => 2 * y ^ 2 * L2 δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (hsec_zero.const_mul (2 * y ^ 2))
    simpa [L2, T] using this
  have hLtail_lim : Tendsto Ltail atTop (𝓝 0) := by simpa [Ltail] using htail_zero
  have hLmean_lim : Tendsto Lmean atTop (𝓝 0) := by
    have h := hscale_zero.neg
    simpa [Lmean] using h
  have hδevent : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ y * δ ≤ 1 ∧ δ ≤ 1 ∧ 2 * y ^ 2 * L2 δ < ε / 8 :=
    by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 2 * y ^ 2 * L2 δ < ε / 8 :=
      hL2lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 8 by linarith))
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 / y :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (eventually_lt_nhds (one_div_pos.mpr hy))
    have h3 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ≤ 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, h1, h2, h3] with δ hδpos hlt hdy hd1; refine ⟨hδpos, ?_,
      hd1, hlt⟩
    have hlt1 : y * δ < 1 := by
      have hmul := mul_lt_mul_of_pos_left hdy hy
      have hyinv : y * (1 / y) = 1 := by field_simp [hy.ne']
      rwa [hyinv] at hmul
    exact hlt1.le
  have hMevent : ∀ᶠ M : ℝ in atTop, 1 < M ∧ y * (|Lmean M| + Ltail M) < ε / 8 := by
    have h1 : ∀ᶠ M : ℝ in atTop, y * (|Lmean M| + Ltail M) < ε / 8 := by
      have hsum : Tendsto (fun M => y * (|Lmean M| + Ltail M)) atTop (𝓝 0) := by
        have h := (hLmean_lim.abs.add hLtail_lim).const_mul y
        simpa using h
      exact hsum.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 8 by linarith))
    filter_upwards [eventually_gt_atTop (1 : ℝ), h1] with M hM hb; exact ⟨hM, hb⟩
  let : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, one_pos⟩
  obtain ⟨δ, hδpos, hyδ, hδ1, hδerr⟩ := Filter.Eventually.exists hδevent
  obtain ⟨M, hM1, hMerr⟩ := Filter.Eventually.exists hMevent
  exact ⟨δ, M, hδpos, hyδ, hδ1, hM1, hδerr, hMerr⟩
end TauCeti.Probability
namespace ProbabilityTheory.iIndepFun
open TauCeti TauCeti.Probability
/-- **Laplace expansion.** Let `X 0, X 1, …` be independent identically distributed real random
variables with `X 0 ≥ -1` a.s., and let the normalized sums converge in distribution to
`S₀(α, 1, s_α, m_α)`, the spectrally positive stable law with Laplace exponent `λ ^ α`, for
`1 < α < 2`, along positive norming constants `B n → ∞` (eventually positive). Then
`n E[exp (-y X 0 / B n) - 1 + y X 0 / B n] → y ^ α` for every `y > 0`. In particular the
convergence implies that `X 0` is integrable with mean `0`, and that `B n → ∞`. -/
theorem tendsto_natCast_mul_integral_phiKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) (hlower : ∀ᵐ ω ∂P, -1 ≤ X 0 ω) {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ}
  (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
  (hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n)
  ∂P) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {y : ℝ} (hy : 0
  < y) : Tendsto (fun n : ℕ ↦ n * ∫ ω, (Real.exp ((-y) * (X 0 ω / B n)) - 1 + y * (X 0 ω / B n)) ∂P)
  atTop (𝓝 (y ^ α)) := by
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  have hαIoc : α ∈ Ioc (1 : ℝ) 2 := ⟨hα.1, hα.2.le⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) Q := by
    refine tendstoInDistribution_of_forall_integral_boundedContinuous (X := X) (B := B)
      (fun i => (hident i).aemeasurable_fst) ?_
    intro F; simpa only [Q] using hconvF F
  have hstableQ : IsStableLawWithIndex α Q := by
    dsimp only [Q]; exact isStableLawWithIndex_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp)
      (stableScale_pos hαIoc) (stableLocation α)
  have hndegQ : ¬ IsDegenerate Q := by
    dsimp only [Q]; exact not_isDegenerate_stableMeasure (α := α) (β := 1)
      (stableScale_pos hαIoc) (stableLocation α)
  have hBtop : Tendsto B atTop atTop := by
    refine hindep.tendsto_norming_atTop (ν := Q) (b := fun _ : ℕ => (0 : ℝ)) hident
      hB hndegQ ?_
    simpa only [sub_zero] using hconvQ
  have hX0int : Integrable (X 0) P := by
    have hconv0 : TendstoInDistribution
        (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n) atTop id (fun _ : ℕ => P) Q := by
      simpa only [sub_zero] using hconvQ
    have h := hindep.memLp_of_tendstoInDistribution (a := B) (b := fun _ : ℕ => (0 : ℝ)) hident
      hstableQ hconv0 hα.1 0
    exact memLp_one_iff_integrable.mp (by simpa using h)
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    have hconv0 : TendstoInDistribution
        (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n) atTop id (fun _ : ℕ => P) Q := by
      simpa only [sub_zero] using hconvQ
    have hcent := Pairwise.tendsto_centering_div_natCast_of_integrable (a := B)
      (b := fun _ : ℕ => (0 : ℝ)) (fun _ _ hij => hindep.indepFun hij) hident hX0int hndegQ hconv0
    have hzero : Tendsto (fun n : ℕ => (0 : ℝ) / n) atTop (𝓝 0) := by
      simp
    have hX0 : P[X 0] = 0 := tendsto_nhds_unique hcent hzero
    exact hX0
  rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]; obtain ⟨δ, M, hδpos, hyδ,
    hδ1, hM1, hδerr, hMerr⟩ :=
    phi_exists_good_parameters hα hy hε
  let T := stableTriplet α hα
  let φ : ℝ → ℝ := phiKernel y
  let L2 : ℝ → ℝ := fun δ => ∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure
  let Ltail : ℝ → ℝ := fun M => ∫ r in Ioi M, r ∂T.levyMeasure
  let Lmean : ℝ → ℝ := fun M => -(M * (scaledStableTriplet α hα M).drift)
  have hB1 : ∀ᶠ n : ℕ in atTop, 1 ≤ B n := hBtop.eventually (eventually_ge_atTop 1)
  have hsecond := fun c (hc : 0 < c) =>
    tendsto_natCast_mul_secondMoment_truncate hindep hident hα hB hconvF hc
  have hnear : Tendsto (fun n : ℕ => n * ∫ ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) atTop
    (𝓝 (L2 δ)) := by
    simpa [L2, T] using hsecond δ hδpos
  have hfar : Tendsto (fun n : ℕ => n * ∫ ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ))
    (X 0 ω / B n)) ∂P) atTop (𝓝 (Lmean M)) := by
    have h := phi_far_tendsto hindep hident hX0int hmean hlower hα hB hBtop hconvF hM1
    simpa [Lmean] using h
  have hcutlim := tendsto_natCast_mul_integral_phiKernel_mul_cutoff (y := y) (δ := δ) (M := M)
    hindep hident hα hconvF hδpos
  have hphi_int : (∫ r : ℝ, φ r ∂T.levyMeasure) = y ^ α := by
    have h := integral_phiKernel_stableTriplet_eq hα hy.le
    simpa only [φ, T] using h
  have hT_int_bound : |(∫ r : ℝ, φ r ∂T.levyMeasure) - ∫ r : ℝ, φ r * cutoff δ M r ∂T.levyMeasure| ≤
    y ^ 2 * L2 δ + y * Ltail M := by
    have h := phi_T_int_bound hα hy hδpos hδ1 hM1 hyδ
    simpa only [φ, T, L2, Ltail] using h
  have hP_abs_bound : ∀ (n : ℕ) (hn : 1 ≤ B n), |(∫ ω : Ω, φ (X 0 ω / B n) ∂P) - ∫ ω : Ω, φ (X 0 ω /
    B n) * cutoff δ M (X 0 ω / B n) ∂P| ≤ y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n)
    ^ 2 ∂P) + y * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P)
    := by
    intro n hn; have h :=
      phi_P_abs_bound hX0int hlower hy hδpos hδ1 hM1 hyδ hn; simpa only [φ] using h
  have hcut_event : ∀ᶠ n : ℕ in atTop, |(n : ℝ) * (∫ ω : Ω, φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B
    n) ∂P) - ∫ r, φ r * cutoff δ M r ∂T.levyMeasure| < ε / 4 := by
    have h := hcutlim.eventually
      (Metric.ball_mem_nhds (∫ r, φ r * cutoff δ M r ∂T.levyMeasure) (by linarith : (0 : ℝ) < ε /
        4))
    filter_upwards [h] with n hn; rw [Real.dist_eq] at hn; simpa only [φ, abs_sub_comm] using hn
  filter_upwards [hB1, hcut_event, hnear.eventually (Metric.ball_mem_nhds (L2 δ) (by positivity : (0
    : ℝ) < ε / (8 * y ^ 2))), hfar.eventually (Metric.ball_mem_nhds (Lmean M) (by positivity : (0 :
    ℝ) < ε / (8 * y)))] with n hn hfc hnd hfd
  have hnd' : (n : ℝ) * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) < L2 δ + ε / (8 *
    y ^ 2) := by
    have h := Metric.mem_ball.mp hnd
    rw [Real.dist_eq, abs_lt] at h; linarith [h.2]
  have hfd' : (n : ℝ) * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B
    n)) ∂P) < |Lmean M| + ε / (8 * y) := by
    have h := Metric.mem_ball.mp hfd
    rw [Real.dist_eq, abs_lt] at h; linarith [h.2, le_abs_self (Lmean M)]
  let E : ℝ := ∫ ω : Ω, φ (X 0 ω / B n) ∂P
  let Fp : ℝ := ∫ ω : Ω, φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n) ∂P
  let E0 : ℝ := ∫ r, φ r ∂T.levyMeasure
  let F0 : ℝ := ∫ r, φ r * cutoff δ M r ∂T.levyMeasure
  have htri : |(n : ℝ) * E - E0| ≤ |(n : ℝ) * Fp - F0| + (n : ℝ) * |E - Fp| + |E0 - F0| := by
    have hEq : (n : ℝ) * E - E0 = ((n : ℝ) * Fp - F0) + ((n : ℝ) * (E - Fp) - (E0 - F0)) := by ring
    rw [hEq]
    calc |((n : ℝ) * Fp - F0) + ((n : ℝ) * (E - Fp) - (E0 - F0))|
        ≤ |(n : ℝ) * Fp - F0| + |(n : ℝ) * (E - Fp) - (E0 - F0)| := abs_add_le _ _
      _ ≤ |(n : ℝ) * Fp - F0| + (|(n : ℝ) * (E - Fp)| + |E0 - F0|) := by
          gcongr
          exact abs_sub _ _
      _ = |(n : ℝ) * Fp - F0| + (n : ℝ) * |E - Fp| + |E0 - F0| := by
          have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
          rw [abs_mul, hnabs]; ring
  have hEFp : |E - Fp| ≤ y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) + y * (∫
    ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P) := by
    exact hP_abs_bound n hn
  have hE0F0 : |E0 - F0| ≤ y ^ 2 * L2 δ + y * Ltail M := by exact hT_int_bound
  have hbound_n : |(n : ℝ) * E - E0| ≤ |(n : ℝ) * Fp - F0| + y ^ 2 * ((n : ℝ) * (∫ ω : Ω,
    (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) + L2 δ) + y * ((n : ℝ) * (∫ ω : Ω, (X 0 ω / B n)
    * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P) + Ltail M) := by
    have hmul := mul_le_mul_of_nonneg_left hEFp (Nat.cast_nonneg n)
    have hstar : |(n : ℝ) * E - E0| ≤ |(n : ℝ) * Fp - F0| + ((n : ℝ) * (y ^ 2 * (∫ ω : Ω,
      (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) + y * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi
      M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P)) + (y ^ 2 * L2 δ + y * Ltail M)) := by
      calc |(n : ℝ) * E - E0|
          ≤ |(n : ℝ) * Fp - F0| + ((n : ℝ) * |E - Fp| + |E0 - F0|) := by
            simpa [add_assoc] using htri
        _ ≤ |(n : ℝ) * Fp - F0| + ((n : ℝ) * (y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B
          n) ^ 2 ∂P) + y * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω /
          B n)) ∂P)) + (y ^ 2 * L2 δ + y * Ltail M)) :=
            add_le_add le_rfl (add_le_add hmul hE0F0)
    refine hstar.trans_eq ?_
    ring
  have hnear_final : y ^ 2 * ((n : ℝ) * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) +
    L2 δ) < ε / 4 := by
    have h := mul_le_mul_of_nonneg_left hnd'.le (sq_nonneg y)
    have hεterm : y ^ 2 * (ε / (8 * y ^ 2)) = ε / 8 := by field_simp [pow_ne_zero 2 hy.ne']
    have hyy : y ^ 2 * (L2 δ + ε / (8 * y ^ 2)) = y ^ 2 * L2 δ + ε / 8 := by rw [mul_add, hεterm]
    have : y ^ 2 * ((n : ℝ) * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) + L2 δ) = y
      ^ 2 * ((n : ℝ) * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P)) + y ^ 2 * L2 δ :=
      by ring
    have hbound : y ^ 2 * ((n : ℝ) * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P)) ≤ y
      ^ 2 * (L2 δ + ε / (8 * y ^ 2)) := h
    have hle := hbound.trans_eq hyy
    rw [this]; linarith [hle, hδerr]
  have hfar_final : y * ((n : ℝ) * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ))
    (X 0 ω / B n)) ∂P) + Ltail M) < ε / 4 := by
    have h := mul_le_mul_of_nonneg_left hfd'.le hy.le
    have hεterm : y * (ε / (8 * y)) = ε / 8 := by field_simp [hy.ne']
    have hyy : y * (|Lmean M| + ε / (8 * y)) = y * |Lmean M| + ε / 8 := by rw [mul_add, hεterm]
    have : y * ((n : ℝ) * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B
      n)) ∂P) + Ltail M) = y * ((n : ℝ) * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1
      : ℝ)) (X 0 ω / B n)) ∂P)) + y * Ltail M := by ring
    have h' := h.trans_eq hyy
    rw [this]; linarith [h', hMerr]
  rw [Real.dist_eq, ← hphi_int]
  simp only [← TauCeti.phiKernel_def]
  -- Fold the local integrals E and E0.
  change |(n : ℝ) * E - E0| < ε
  linarith [hbound_n, hfc, hnear_final, hfar_final]
end ProbabilityTheory.iIndepFun
