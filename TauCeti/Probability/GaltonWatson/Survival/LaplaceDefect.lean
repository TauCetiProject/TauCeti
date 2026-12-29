/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Survival.TripletTail
/-!
# Laplace asymptotics and cutoff estimates
Cutoff/truncation estimates and the fixed-scale Laplace expansion for the generating-function
defect.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- The Laplace kernel `exp (-y r) - 1 + y r`. -/
@[expose] def phiKernel (y r : ℝ) : ℝ := Real.exp ((-y) * r) - 1 + y * r
/-- Truncated first-moment convergence for normalized sums of i.i.d. variables. -/
theorem tendsto_natCast_mul_integral_truncate_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ} (hB : ∀ n : ℕ, 0 < B n) (hconvF : ∀ F : ℝ →ᵇ
  ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n) ∂P) atTop (𝓝 (∫ y, F y
  ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {c : ℝ} (hc : 0 < c) : Tendsto (fun n :
  ℕ ↦ n * ∫ ω, Real.truncate (c * B n) (X 0 ω) / B n ∂P) atTop (𝓝 (c * (((stableTriplet α
  hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).drift))) := by
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  let Qc := Q.map (fun x : ℝ => c⁻¹ * x)
  have hα0 : α ∈ Ioo 0 2 := ⟨by linarith [hα.1], hα.2⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  let : IsProbabilityMeasure Qc := by
    rw [show Qc = Q.map (fun x : ℝ => c⁻¹ * x) from rfl]; infer_instance
  have hconv_c : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / (c * B n)) atTop
    id (fun _ => P) Qc := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (ι := ℕ) (E := ℝ) (Ω := fun _ : ℕ => Ω) (Ω' := ℝ)
      (μ := fun _ : ℕ => P) (μ' := Qc) (Z := id)
      (X := fun n ω => (∑ i ∈ Finset.range n, X i ω) / (c * B n)) (l := atTop)
      ℝ (fun n => by
        refine (Finset.aemeasurable_sum (Finset.range n) fun i _ => (hident
          i).aemeasurable_fst).div_const (c * B n) |>.congr ?_
        filter_upwards with ω; simp [Finset.sum_apply]) aemeasurable_id).2 ?_
    intro F
    let G : ℝ →ᵇ ℝ := F.compContinuous ⟨fun y : ℝ => c⁻¹ * y, by fun_prop⟩
    have h := hconvF G
    have hleft : (fun n : ℕ => ∫ x, F ((∑ i ∈ Finset.range n, X i x) / (c * B n)) ∂P) = fun n : ℕ =>
      ∫ x, G ((∑ i ∈ Finset.range n, X i x) / B n) ∂P := by
      funext n; refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only [G,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]; congr 1; field_simp
        [hc.ne', (hB n).ne']
    have hright : (∫ ω, F (id ω) ∂Qc) = ∫ y, G y ∂Q := by
      simp only [id_eq]; rw [show Qc = Q.map (fun y : ℝ => c⁻¹ * y) from rfl]; rw [integral_map (by
        fun_prop : Measurable fun y : ℝ => c⁻¹ * y).aemeasurable
        F.continuous.aestronglyMeasurable]; simp only [G,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    rw [hleft, hright]; simpa only [Q] using h
  have hQstable : IsStableLaw Q :=
    (isStableLawWithIndex_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) (stableScale_pos ⟨hα.1,
      hα.2.le⟩) (stableLocation α)).isStableLaw
  have hQcstable : IsStableLaw Qc := by
    have h := hQstable.map_mul_add (a := c⁻¹) (by positivity) 0
    simpa only [Qc, add_zero] using h
  let Tc : LevyTriplet := (stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0
  have hTc : HasLevyTriplet Qc Tc := by
    have h := (hasLevyTriplet_stableTriplet hα).map_mul_add (a := c⁻¹) (by positivity) 0
    simpa only [Qc, Tc, add_zero] using h
  have hconv_c' : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / (c * B
    n)) atTop id (fun _ => P) Qc := by
    simpa using hconv_c
  have h := hindep.tendsto_natCast_mul_integral_truncate_sub_div (b := fun _ => (0 : ℝ))
    (a := fun n => c * B n) hident hQcstable hTc hconv_c'
  have hlim : Tendsto (fun n : ℕ ↦ (n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n)) atTop
    (𝓝 Tc.drift) := by
    simpa only [sub_zero, abs_of_pos (mul_pos hc (hB _))] using h
  have hcpos : c ≠ 0 := hc.ne'
  have h2 := hlim.const_mul c
  refine h2.congr' ?_
  filter_upwards with n; have hBn : (B n) ≠ 0 := (hB n).ne'; rw [integral_div]; field_simp [hcpos,
    hBn]
/-- Truncated second-moment convergence for normalized sums of i.i.d. variables. -/
theorem tendsto_natCast_mul_secondMoment_truncate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ} (hB : ∀ n : ℕ, 0 < B n) (hconvF : ∀ F : ℝ →ᵇ
  ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n) ∂P) atTop (𝓝 (∫ y, F y
  ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {c : ℝ} (hc : 0 < c) : Tendsto (fun n :
  ℕ ↦ n * ∫ ω, (Real.truncate (c * B n) (X 0 ω) / B n) ^ 2 ∂P) atTop (𝓝 (∫ r in Icc (-c) c, r ^ 2
  ∂(stableTriplet α hα).levyMeasure)) := by
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  let Qc := Q.map (fun x : ℝ => c⁻¹ * x)
  have hα0 : α ∈ Ioo 0 2 := ⟨by linarith [hα.1], hα.2⟩
  have hα1 : α ∈ Ioc 1 2 := ⟨hα.1, hα.2.le⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  let : IsProbabilityMeasure Qc := by
    rw [show Qc = Q.map (fun x : ℝ => c⁻¹ * x) from rfl]; infer_instance
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hconv_c : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / (c * B n)) atTop
    id (fun _ => P) Qc := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (ι := ℕ) (E := ℝ) (Ω := fun _ : ℕ => Ω) (Ω' := ℝ)
      (μ := fun _ : ℕ => P) (μ' := Qc) (Z := id)
      (X := fun n ω => (∑ i ∈ Finset.range n, X i ω) / (c * B n)) (l := atTop)
      ℝ (fun n => by
        refine (Finset.aemeasurable_sum (Finset.range n) fun i _ => (hident
          i).aemeasurable_fst).div_const (c * B n) |>.congr ?_
        filter_upwards with ω; simp [Finset.sum_apply]) aemeasurable_id).2 ?_
    intro F
    let G : ℝ →ᵇ ℝ := F.compContinuous ⟨fun y : ℝ => c⁻¹ * y, by fun_prop⟩
    have h := hconvF G
    have hleft : (fun n : ℕ => ∫ x, F ((∑ i ∈ Finset.range n, X i x) / (c * B n)) ∂P) = fun n : ℕ =>
      ∫ x, G ((∑ i ∈ Finset.range n, X i x) / B n) ∂P := by
      funext n; refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only [G,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]; congr 1; field_simp
        [hc.ne', (hB n).ne']
    have hright : (∫ ω, F (id ω) ∂Qc) = ∫ y, G y ∂Q := by
      simp only [id_eq]; rw [show Qc = Q.map (fun y : ℝ => c⁻¹ * y) from rfl]; rw [integral_map (by
        fun_prop : Measurable fun y : ℝ => c⁻¹ * y).aemeasurable
        F.continuous.aestronglyMeasurable]; simp only [G,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    rw [hleft, hright]; simpa only [Q] using h
  have hQstable : IsStableLaw Q :=
    (isStableLawWithIndex_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) (stableScale_pos hα1)
      (stableLocation α)).isStableLaw
  have hQcstable : IsStableLaw Qc := by
    have h := hQstable.map_mul_add (a := c⁻¹) (by positivity) 0
    simpa only [Qc, add_zero] using h
  let Tc : LevyTriplet := (stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0
  have hTc : HasLevyTriplet Qc Tc := by
    have h := (hasLevyTriplet_stableTriplet hα).map_mul_add (a := c⁻¹) (by positivity) 0
    simpa only [Qc, Tc, add_zero] using h
  have hconv_c' : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / (c * B
    n)) atTop id (fun _ => P) Qc := by
    simpa using hconv_c
  have hmean : Tendsto (fun n : ℕ => (n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n))
    atTop (𝓝 Tc.drift) := by
    have h := hindep.tendsto_natCast_mul_integral_truncate_sub_div (b := fun _ => (0 : ℝ))
      (a := fun n => c * B n) hident hQcstable hTc hconv_c'
    simpa only [sub_zero, abs_of_pos (mul_pos hc (hB _))] using h
  have hvar : Tendsto (fun n : ℕ => n * Var[fun ω => Real.truncate (c * B n) (X 0 ω); P] / (c * B n)
    ^ 2) atTop (𝓝 Tc.truncVar) := by
    have h := hindep.tendsto_natCast_mul_variance_truncate_div_sq (b := fun _ => (0 : ℝ))
      (a := fun n => c * B n) hident hQcstable hTc hconv_c'
    simpa only [abs_of_pos (mul_pos hc (hB _))] using h
  have hmean_lim : Tendsto (fun n : ℕ => ((n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n))
    ^ 2 / n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (((n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n)) ^
      2) / n) atTop (𝓝 0) := by
      have hsq := (hmean.pow 2).div_atTop tendsto_natCast_atTop_atTop
      simpa using hsq
    exact h2
  have hcTc : c ^ 2 * Tc.truncVar = ∫ r in Icc (-c) c, r ^ 2 ∂(stableTriplet α hα).levyMeasure := by
    have h := stableTriplet_scale_truncVar_eq hα hc
    change c ^ 2 * (((stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).truncVar) = _; rw
      [h]; field_simp [hc.ne']
  have hlim0 : Tendsto (fun n : ℕ => c ^ 2 * (n * Var[fun ω => Real.truncate (c * B n) (X 0 ω); P] /
    (c * B n) ^ 2 + ((n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n)) ^ 2 / n)) atTop (𝓝
    (c ^ 2 * Tc.truncVar)) := by
    simpa only [add_zero] using (hvar.add hmean_lim).const_mul (c ^ 2)
  have hlim : Tendsto (fun n : ℕ => c ^ 2 * (n * Var[fun ω => Real.truncate (c * B n) (X 0 ω); P] /
    (c * B n) ^ 2 + ((n * ∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) / (c * B n)) ^ 2 / n)) atTop (𝓝
    (∫ r in Icc (-c) c, r ^ 2 ∂(stableTriplet α hα).levyMeasure)) := by
    rw [← hcTc]; exact hlim0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn; have hBn : 0 < B n := hB n; have hnR : (0 : ℝ) <
    n := Nat.cast_pos.mpr hn
  have hY : MemLp (fun ω => Real.truncate (c * B n) (X 0 ω)) 2 P := by
    refine MemLp.of_bound ?_ (c * B n) ?_
    · exact ((Real.measurable_truncate (c * B n)).comp_aemeasurable hX).aestronglyMeasurable
    · filter_upwards with ω
      simpa only [Real.norm_eq_abs] using Real.abs_truncate_le (mul_pos hc hBn).le (X 0 ω)
  have hvar_eq : Var[fun ω => Real.truncate (c * B n) (X 0 ω); P] = (∫ ω, (Real.truncate (c * B n)
    (X 0 ω)) ^ 2 ∂P) - (∫ ω, Real.truncate (c * B n) (X 0 ω) ∂P) ^ 2 := by
    rw [variance_eq_sub hY]; rfl
  have hint_sq : ∫ ω, (Real.truncate (c * B n) (X 0 ω) / B n) ^ 2 ∂P = (∫ ω, (Real.truncate (c * B
    n) (X 0 ω)) ^ 2 ∂P) / (B n) ^ 2 := by
    have hfun : (fun ω => (Real.truncate (c * B n) (X 0 ω) / B n) ^ 2) = fun ω => (Real.truncate (c
      * B n) (X 0 ω)) ^ 2 * (B n)⁻¹ ^ 2 := by
      funext ω; field_simp [hBn.ne']
    rw [hfun, integral_mul_const]; field_simp [hBn.ne']
  rw [hvar_eq, hint_sq]; field_simp [hBn.ne', hnR.ne', hc.ne']; ring
/-- A continuous cutoff equal to `0` near `0`, `1` on `[δ, M]`, and `0` outside `[0, M + 1]`. -/
noncomputable def cutoff (δ M r : ℝ) : ℝ :=
  max 0 (min 1 ((|r| - δ / 2) / (δ / 2))) * max 0 (min 1 (M + 1 - |r|))
/-- The cutoff `cutoff δ M` is continuous. -/
theorem cutoff_continuous (δ M : ℝ) : Continuous (cutoff δ M) := by unfold cutoff; fun_prop
/-- The cutoff `cutoff δ M` is nonnegative. -/
theorem cutoff_nonneg (δ M r : ℝ) : 0 ≤ cutoff δ M r := by
  unfold cutoff; exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
/-- The cutoff `cutoff δ M` is bounded by `1`. -/
theorem cutoff_le_one (δ M r : ℝ) : cutoff δ M r ≤ 1 := by
  unfold cutoff; have h1 : max 0 (min 1 ((|r| - δ / 2) / (δ / 2))) ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  have h2 : max 0 (min 1 (M + 1 - |r|)) ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  have h0 : 0 ≤ max 0 (min 1 ((|r| - δ / 2) / (δ / 2))) := le_max_left _ _
  have h0' : 0 ≤ max 0 (min 1 (M + 1 - |r|)) := le_max_left _ _
  nlinarith [mul_nonneg h0 h0', h1, h2]
/-- The cutoff `cutoff δ M` vanishes for `|r| < δ / 2`. -/
theorem cutoff_eq_zero_near {δ M r : ℝ} (hδ : 0 < δ) (hr : |r| < δ / 2) : cutoff δ M r = 0 := by
  unfold cutoff
  have hquot : (|r| - δ / 2) / (δ / 2) < 0 := by
    apply div_neg_of_neg_of_pos
    · linarith
    · linarith
  have hm : min 1 ((|r| - δ / 2) / (δ / 2)) ≤ 0 :=
    (min_le_right _ _).trans hquot.le
  rw [max_eq_left hm, zero_mul]
/-- The cutoff `cutoff δ M` equals `1` for `δ ≤ |r| ≤ M`. -/
theorem cutoff_eq_one_mid {δ M r : ℝ} (hδ : 0 < δ) (hdr : δ ≤ |r|) (hrM : |r| ≤ M) : cutoff δ M r =
  1 := by
  unfold cutoff
  have hquot : 1 ≤ (|r| - δ / 2) / (δ / 2) := by rw [le_div_iff₀ (half_pos hδ)]; linarith
  have hm1 : min 1 ((|r| - δ / 2) / (δ / 2)) = 1 := min_eq_left hquot
  have h1 : max 0 (min 1 ((|r| - δ / 2) / (δ / 2))) = 1 := by rw [hm1]; norm_num
  have hm2 : 1 ≤ M + 1 - |r| := by linarith
  have h2 : min 1 (M + 1 - |r|) = 1 := min_eq_left hm2
  have hmax2 : max 0 (min 1 (M + 1 - |r|)) = 1 := by rw [h2]; norm_num
  rw [h1, hmax2, mul_one]
/-- The cutoff `cutoff δ M` vanishes for `M + 1 ≤ |r|`. -/
theorem cutoff_eq_zero_far {δ M r : ℝ} (hr : M + 1 ≤ |r|) : cutoff δ M r = 0 := by
  unfold cutoff
  have hneg : M + 1 - |r| ≤ 0 := by linarith
  have hm : min 1 (M + 1 - |r|) ≤ 0 := (min_le_right _ _).trans hneg
  rw [max_eq_left hm, mul_zero]
/-- Cutoff-regularized Laplace integrals converge to the corresponding Lévy-measure integral. -/
theorem phi_cutoff_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {α : ℝ} (hα
  : α ∈ Ioo 1 2) {B : ℕ → ℝ} (_hB : ∀ n : ℕ, 0 < B n) (hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫
  x, F ((∑ i ∈ Finset.range n, X i x) / B n) ∂P) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale
  α) (stableLocation α))))) {y : ℝ} (hy : 0 < y) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 < M) : Tendsto (fun
  n : ℕ => n * ∫ ω, phiKernel y (X 0 ω / B n) * cutoff δ M (X 0 ω / B n) ∂P) atTop (𝓝 (∫ r,
  phiKernel y r * cutoff δ M r ∂(stableTriplet α hα).levyMeasure)) := by
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  let T := stableTriplet α hα
  let φ : ℝ → ℝ := fun r => Real.exp ((-y) * r) - 1 + y * r
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id (fun
    _ => P) Q := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (ι := ℕ) (E := ℝ) (Ω := fun _ : ℕ => Ω) (Ω' := ℝ)
      (μ := fun _ : ℕ => P) (μ' := Q) (Z := id)
      (X := fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) (l := atTop)
      ℝ (fun n => by
        refine (Finset.aemeasurable_sum (Finset.range n) fun i _ => (hident
          i).aemeasurable_fst).div_const (B n) |>.congr ?_
        filter_upwards with ω; simp [Finset.sum_apply]) aemeasurable_id).2 ?_
    intro F; simpa only [id_eq] using hconvF F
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
  let f : ℝ → ℝ := fun r => φ r * cutoff δ M r
  have hcont : Continuous f := by unfold f φ cutoff; fun_prop
  let C : ℝ := Real.exp (y * (M + 1)) + 1 + y * (M + 1)
  have hC : ∀ r, |f r| ≤ C := by
    intro r
    by_cases hr : |r| ≤ M + 1
    · have hχabs : |cutoff δ M r| ≤ 1 := by
        rw [abs_of_nonneg (cutoff_nonneg δ M r)]; exact cutoff_le_one δ M r
      have hexp : |Real.exp ((-y) * r)| ≤ Real.exp (y * (M + 1)) := by
        rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.mpr; have hr1 : r ≤ M + 1 :=
          (le_abs_self r).trans hr
        have hr2 : -(M + 1) ≤ r := by linarith [neg_abs_le r, hr]
        nlinarith [hy, hr1, hr2]
      have hphi : |φ r| ≤ Real.exp (y * (M + 1)) + 1 + y * (M + 1) := by
        have h1 : |φ r| ≤ |Real.exp ((-y) * r)| + 1 + y * |r| := by
          have habs : |y * r| = y * |r| := by rw [abs_mul, abs_of_pos hy]
          calc
            |φ r| = |(Real.exp ((-y) * r) - 1) + y * r| := rfl
            _ ≤ |Real.exp ((-y) * r) - 1| + |y * r| := abs_add_le _ _
            _ ≤ (|Real.exp ((-y) * r)| + 1) + y * |r| := by
              have hsub : |Real.exp ((-y) * r) - 1| ≤ |Real.exp ((-y) * r)| + 1 := by
                simpa [abs_one] using abs_sub (Real.exp ((-y) * r)) (1 : ℝ)
              rw [habs]; linarith
            _ = |Real.exp ((-y) * r)| + 1 + y * |r| := by ring
        have hyr : y * |r| ≤ y * (M + 1) := by gcongr
        linarith [h1, hexp]
      rw [abs_mul]
      calc |φ r| * |cutoff δ M r| ≤ |φ r| * 1 := by gcongr
        _ = |φ r| := mul_one _
        _ ≤ C := hphi
    · have hzero : cutoff δ M r = 0 := cutoff_eq_zero_far (le_of_not_ge hr)
      have hCnonneg : 0 ≤ C := by positivity
      simp [f, hzero, hCnonneg]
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
  simpa only [f, φ, phiKernel] using hmap
private theorem phi_integral_eq {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 < y) : (∫ r, phiKernel y
  r ∂(stableTriplet α hα).levyMeasure) = y ^ α := by
  let T := stableTriplet α hα
  let φ : ℝ → ℝ := fun r => Real.exp ((-y) * r) - 1 + y * r
  change (∫ r, φ r ∂T.levyMeasure) = y ^ α; have hTν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r :=
    stableTriplet_ae_nonneg hα; have hdrift : T.drift = -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure :=
    stableTriplet_drift_eq hα
  have hLK : Integrable (TauCeti.levyLaplaceIntegrand y) T.levyMeasure :=
    T.integrable_levyLaplaceIntegrand hTν hy.le
  have hI : Integrable ((Ioi (1 : ℝ)).indicator (fun r => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (stableTriplet_integrableOn_id_Ioi_one hα)
  have hae : (fun r => φ r) =ᵐ[T.levyMeasure] fun r => TauCeti.levyLaplaceIntegrand y r + y * ((Ioi
    (1 : ℝ)).indicator (fun r => r) r) := by
    filter_upwards [hTν] with r hr
    by_cases hr1 : r ≤ 1
    · have htr : Real.truncate 1 r = r := by
        rw [Real.truncate_of_abs_le (by rwa [abs_of_nonneg hr])]
      have hnot : r ∉ Ioi (1 : ℝ) := not_lt.mpr hr1
      simp only [φ, TauCeti.levyLaplaceIntegrand_def, htr, indicator_of_notMem hnot, mul_zero,
        add_zero]
    · have hrgt : 1 < r := lt_of_not_ge hr1
      have htr : Real.truncate 1 r = 0 := by
        rw [Real.truncate_of_lt_abs (by rwa [abs_of_nonneg hr])]
      simp only [φ, TauCeti.levyLaplaceIntegrand_def, htr, mul_zero, add_zero, indicator_of_mem
        (mem_Ioi.mpr hrgt)]
  rw [integral_congr_ae hae, integral_add hLK (hI.const_mul y), integral_const_mul,
    integral_indicator measurableSet_Ioi]; have htl := stableTriplet_logLaplace hα hy
  have hlog : TauCeti.tripletLogLaplace T y = -T.drift * y + ∫ r, TauCeti.levyLaplaceIntegrand y r
    ∂T.levyMeasure := by
    rw [TauCeti.tripletLogLaplace_def, stableTriplet_gaussVar, NNReal.coe_zero, zero_mul, zero_div,
      add_zero]
  rw [hlog] at htl; have hdr : T.drift = -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure := hdrift; rw [hdr]
    at htl; linarith
private theorem phi_far_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) (hX0int : Integrable (X 0) P) (hmean : ∫ ω, X 0 ω ∂P = 0) (hlower : ∀ᵐ ω ∂P, -1 ≤ X
  0 ω) {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ} (hB : ∀ n : ℕ, 0 < B n) (hBtop : Tendsto B atTop
  atTop) (hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n)
  ∂P) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {M : ℝ} (hMpos :
  0 < M) (hM1 : 1 < M) : Tendsto (fun n : ℕ => n * ∫ ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ =>
  (1 : ℝ)) (X 0 ω / B n)) ∂P) atTop (𝓝 (-(M * (scaledStableTriplet α hα M).drift))) := by
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hB1 : ∀ᶠ n : ℕ in atTop, 1 ≤ B n := hBtop.eventually (eventually_ge_atTop 1)
  have htruncM := tendsto_natCast_mul_integral_truncate_div hindep hident hα hB hconvF hMpos
  have hmeanEq : M * (((stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hMpos)) 0).drift) = M *
    (scaledStableTriplet α hα M).drift := by
    rw [scaledStableTriplet_eq hα hMpos]
  have htrunc' : Tendsto (fun n : ℕ => n * ∫ ω, Real.truncate (M * B n) (X 0 ω) / B n ∂P) atTop (𝓝
    (M * (scaledStableTriplet α hα M).drift)) := by
    rw [← hmeanEq]; exact htruncM
  refine htrunc'.neg.congr' ?_
  filter_upwards [hB1] with n hn; have hRint : Integrable (fun ω : Ω => X 0 ω / B n) P :=
    hX0int.div_const _
  have htrunc_int : Integrable (fun ω : Ω => Real.truncate (M * B n) (X 0 ω) / B n) P := by
    refine Integrable.of_bound ?_ M (ae_of_all _ fun ω => ?_)
    · exact ((Real.measurable_truncate (M * B n)).comp_aemeasurable hX).div_const
        (B n) |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hB n), div_le_iff₀ (hB n)]
      simpa [mul_comm] using Real.abs_truncate_le
        (mul_nonneg hMpos.le (hB n).le) (X 0 ω)
  have hae : (fun ω : Ω => (X 0 ω / B n) * (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) =ᵐ[P]
    fun ω : Ω => X 0 ω / B n - Real.truncate (M * B n) (X 0 ω) / B n := by
    filter_upwards [hlower] with ω hlow; have hBpos : 0 < B n := hB n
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
private theorem phi_T_point_bound {α : ℝ} (hα : α ∈ Ioo 1 2) {y δ M : ℝ} (hy : 0 < y) (hδpos : 0 <
  δ) (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ : y * δ ≤ 1) : ∀ᵐ r ∂(stableTriplet α
  hα).levyMeasure, |phiKernel y r - phiKernel y r * cutoff δ M r| ≤ y ^ 2 * ((Icc (-δ) δ).indicator
  (fun r : ℝ => r ^ 2) r) + y * ((Ioi M).indicator (fun r : ℝ => r) r) := by
  let T := stableTriplet α hα
  let φ : ℝ → ℝ := fun r => Real.exp ((-y) * r) - 1 + y * r
  let Nδ : ℝ → ℝ := (Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2)
  let Ftail : ℝ → ℝ := (Ioi M).indicator (fun r : ℝ => r)
  change ∀ᵐ r ∂T.levyMeasure, |φ r - φ r * cutoff δ M r| ≤ y ^ 2 * Nδ r + y * Ftail r; have hTν : ∀ᵐ
    r ∂T.levyMeasure, 0 ≤ r := stableTriplet_ae_nonneg hα; filter_upwards [hTν] with r hr
  have hfact : φ r - φ r * cutoff δ M r = φ r * (1 - cutoff δ M r) := by ring
  by_cases hnear : |r| ≤ δ
  · have hphi : |φ r| ≤ y ^ 2 * r ^ 2 := by
      have hyR : |(-y) * r| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_pos hy, abs_of_nonneg hr]
        have hrδ : r ≤ δ := by rw [← abs_of_nonneg hr]; exact hnear
        nlinarith [mul_le_mul_of_nonneg_left hrδ hy.le, hyδ]
      have h := Real.abs_exp_sub_one_sub_id_le (x := (-y) * r) hyR
      have heq : φ r = Real.exp ((-y) * r) - 1 - (-y) * r := by unfold φ; ring
      rw [heq]
      calc |Real.exp ((-y) * r) - 1 - (-y) * r| ≤ ((-y) * r) ^ 2 := h
        _ = y ^ 2 * r ^ 2 := by ring
    have hN : Nδ r = r ^ 2 := by
      unfold Nδ
      have hmem : r ∈ Icc (-δ) δ := by
        have habs := abs_le.mp hnear
        exact ⟨habs.1, habs.2⟩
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
    rw [hfact, abs_mul, hN, hF0, mul_zero, add_zero]; nlinarith [mul_le_mul hphi hcabs (abs_nonneg
      (1 - cutoff δ M r)) (mul_nonneg (sq_nonneg y) (sq_nonneg r))]
  · have hδle : δ < |r| := lt_of_not_ge hnear
    by_cases hmid : |r| ≤ M
    · have hc1 : cutoff δ M r = 1 := cutoff_eq_one_mid hδpos hδle.le hmid
      have hN0 : Nδ r = 0 := by
        unfold Nδ
        have hnot : r ∉ Icc (-δ) δ := by intro hmem; exact hnear (abs_le.mpr ⟨hmem.1, hmem.2⟩)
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
        rw [abs_of_nonpos hle] at hfarM; linarith [hM1]
      have hF : Ftail r = r := by
        unfold Ftail; rw [indicator_of_mem (mem_Ioi.mpr (by rwa [abs_of_pos hrpos] at hfarM))]
      have hN0 : Nδ r = 0 := by
        unfold Nδ
        have hnot : r ∉ Icc (-δ) δ := by
          intro hmem; have habs := abs_le.mpr ⟨hmem.1, hmem.2⟩; linarith [hδ1, hM1, hfarM]
        rw [indicator_of_notMem hnot]
      have hphi_nonneg : 0 ≤ φ r := by
        unfold φ
        have harg : (-y) * r = -(y * r) := by ring
        rw [harg]; linarith [Real.one_sub_le_exp_neg (y * r)]
      have hphi_le : φ r ≤ y * r := by
        unfold φ
        have harg : (-y) * r = -(y * r) := by ring
        rw [harg]; have hexp : Real.exp (-(y * r)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hy, hrpos])
        linarith
      have hcabs : |1 - cutoff δ M r| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (cutoff_le_one δ M r))]; linarith [cutoff_nonneg δ M r]
      rw [hfact, abs_mul, hN0, hF]; simp only [mul_zero, zero_add]; rw [abs_of_nonneg
        hphi_nonneg]; have hmul := mul_le_mul hphi_le hcabs (abs_nonneg _) (mul_nonneg hy.le
        hrpos.le); nlinarith [hmul]
private theorem phi_P_point_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → ℝ} {B : ℕ → ℝ} (hB : ∀ n : ℕ, 0 < B n) (hlower : ∀ᵐ ω ∂P, -1
  ≤ X 0 ω) {y δ M : ℝ} (hy : 0 < y) (hδpos : 0 < δ) (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ
  : y * δ ≤ 1) {n : ℕ} (hn : 1 ≤ B n) : ∀ᵐ ω ∂P, |phiKernel y (X 0 ω / B n) - phiKernel y (X 0 ω / B
  n) * cutoff δ M (X 0 ω / B n)| ≤ y ^ 2 * (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 + y * ((X 0 ω
  / B n) * (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) := by
  let φ : ℝ → ℝ := fun r => Real.exp ((-y) * r) - 1 + y * r
  change ∀ᵐ ω ∂P, |φ (X 0 ω / B n) - φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n)| ≤
    y ^ 2 * (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 +
      y * ((X 0 ω / B n) * (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n))
  filter_upwards [hlower] with ω hlow; have hBpos : 0 < B n := hB n
  have hRlow : -M ≤ X 0 ω / B n := by
    have h2 : (-1) / B n ≤ X 0 ω / B n :=
      div_le_div_of_nonneg_right hlow hBpos.le
    have h3 : 1 / B n ≤ 1 := by rw [div_le_one hBpos]; exact hn
    have h4 : -1 ≤ (-1) / B n := by rw [neg_div]; linarith [h3]
    linarith [hM1, h2, h4]
  have hc0 : 0 ≤ cutoff δ M (X 0 ω / B n) := cutoff_nonneg _ _ _
  have hc1 : cutoff δ M (X 0 ω / B n) ≤ 1 := cutoff_le_one _ _ _
  have hcfac : |1 - cutoff δ M (X 0 ω / B n)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hc1)]; linarith
  by_cases hnear : |X 0 ω / B n| ≤ δ
  · have hphi : |φ (X 0 ω / B n)| ≤ y ^ 2 * (X 0 ω / B n) ^ 2 := by
      have hyR : |(-y) * (X 0 ω / B n)| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_pos hy]
        calc y * |X 0 ω / B n| ≤ y * δ := by gcongr
          _ ≤ 1 := hyδ
      have h := Real.abs_exp_sub_one_sub_id_le (x := (-y) * (X 0 ω / B n)) hyR
      have heq : φ (X 0 ω / B n) = Real.exp ((-y) * (X 0 ω / B n)) - 1 - (-y) * (X 0 ω / B n) := by
        unfold φ; ring
      rw [heq]
      have hsq : ((-y) * (X 0 ω / B n)) ^ 2 = y ^ 2 * (X 0 ω / B n) ^ 2 := by ring
      calc |Real.exp ((-y) * (X 0 ω / B n)) - 1 - (-y) * (X 0 ω / B n)|
          ≤ ((-y) * (X 0 ω / B n)) ^ 2 := h
        _ = y ^ 2 * (X 0 ω / B n) ^ 2 := hsq
    have htr : Real.truncate (δ * B n) (X 0 ω) / B n = X 0 ω / B n := by
      have habsX : |X 0 ω| ≤ δ * B n := by
        have hXeq : (X 0 ω / B n) * B n = X 0 ω := by field_simp [hBpos.ne']
        have : |X 0 ω / B n| * B n ≤ δ * B n :=
          mul_le_mul_of_nonneg_right hnear hBpos.le
        rw [← hXeq, abs_mul, abs_of_pos hBpos]; exact this
      rw [Real.truncate_of_abs_le habsX, div_eq_mul_inv]
    have hindfar : (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n) = 0 := by
      have hnot : X 0 ω / B n ∉ Ioi M := by
        simp only [mem_Ioi, not_lt]
        have hδM : δ ≤ M := by linarith [hδ1, hM1]
        have hRle : X 0 ω / B n ≤ δ := (le_abs_self _).trans hnear
        linarith [hδM, hRle]
      rw [indicator_of_notMem hnot]
    have hfact : φ (X 0 ω / B n) - φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n) = φ (X 0 ω / B n) * (1
      - cutoff δ M (X 0 ω / B n)) := by ring
    rw [hfact, abs_mul, htr, hindfar, mul_zero, mul_zero, add_zero]; have h1 := mul_le_mul hphi
      hcfac (abs_nonneg (1 - cutoff δ M (X 0 ω / B n)))
      (by positivity)
    nlinarith [h1]
  · have hδle : δ < |X 0 ω / B n| := lt_of_not_ge hnear
    by_cases hmid : |X 0 ω / B n| ≤ M
    · have hc1' : cutoff δ M (X 0 ω / B n) = 1 :=
        cutoff_eq_one_mid hδpos hδle.le hmid
      have hind : (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n) = 0 := by
        have hnot : X 0 ω / B n ∉ Ioi M := by
          simp only [mem_Ioi, not_lt]; have hRle : X 0 ω / B n ≤ M := (le_abs_self _).trans
            hmid; linarith
        rw [indicator_of_notMem hnot]
      rw [hc1', mul_one, sub_self, abs_zero, hind, mul_zero, mul_zero, add_zero]; exact mul_nonneg
        (sq_nonneg y) (sq_nonneg _)
    · have hfar : M < |X 0 ω / B n| := lt_of_not_ge hmid
      have hRpos : 0 < X 0 ω / B n := by
        by_contra hnot
        have hle : X 0 ω / B n ≤ 0 := le_of_not_gt hnot
        have := abs_of_nonpos hle
        rw [this] at hfar; linarith [hM1]
      have hmem : X 0 ω / B n ∈ Ioi M :=
        mem_Ioi.mpr (by rwa [abs_of_pos hRpos] at hfar)
      have hind : (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n) = 1 := by
        rw [indicator_of_mem hmem]
      have hphi_nonneg : 0 ≤ φ (X 0 ω / B n) := by
        unfold φ; have h := Real.one_sub_le_exp_neg (y * X 0 ω / B n)
        have harg : (-y) * (X 0 ω / B n) = -(y * X 0 ω / B n) := by ring
        rw [harg]; linarith
      have hphi_le : φ (X 0 ω / B n) ≤ y * (X 0 ω / B n) := by
        unfold φ
        have harg : (-y) * (X 0 ω / B n) = -(y * X 0 ω / B n) := by ring
        rw [harg]; have hexp : Real.exp (-(y * X 0 ω / B n)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hy, hRpos])
        linarith
      have htr0 : Real.truncate (δ * B n) (X 0 ω) / B n = 0 := by
        have hgt : δ * B n < |X 0 ω| := by
          have hδM : δ ≤ M := by linarith [hδ1, hM1]
          have hlt : δ < |X 0 ω / B n| := lt_of_le_of_lt hδM hfar
          have hm := mul_lt_mul_of_pos_right hlt hBpos
          have hXeq : (X 0 ω / B n) * B n = X 0 ω := by field_simp [hBpos.ne']
          have habs : |X 0 ω| = |X 0 ω / B n| * B n := by
            calc |X 0 ω| = |(X 0 ω / B n) * B n| := by rw [hXeq]
              _ = |X 0 ω / B n| * B n := by rw [abs_mul, abs_of_pos hBpos]
          linarith
        rw [Real.truncate_of_lt_abs hgt, zero_div]
      have hfact : φ (X 0 ω / B n) - φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n) = φ (X 0 ω / B n) *
        (1 - cutoff δ M (X 0 ω / B n)) := by ring
      rw [hfact, abs_mul, htr0, hind]
      have hcabs : |1 - cutoff δ M (X 0 ω / B n)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hc1)]; linarith
      have hphi_abs : |φ (X 0 ω / B n)| = φ (X 0 ω / B n) := abs_of_nonneg hphi_nonneg
      rw [hphi_abs]; have hmul := mul_le_mul hphi_le hcabs (abs_nonneg _) (mul_nonneg hy.le
        hRpos.le); nlinarith [hmul]
private theorem phi_cutoff_bound {y δ M : ℝ} (hy : 0 < y) (hM1 : 1 < M) : ∀ r : ℝ, |(fun r : ℝ =>
  Real.exp ((-y) * r) - 1 + y * r) r * cutoff δ M r| ≤ Real.exp (y * (M + 1)) + 1 + y * (M + 1) :=
  by
  let φ : ℝ → ℝ := fun r => Real.exp ((-y) * r) - 1 + y * r
  let Cval : ℝ := Real.exp (y * (M + 1)) + 1 + y * (M + 1)
  change ∀ r : ℝ, |φ r * cutoff δ M r| ≤ Cval; intro r
  by_cases hr : |r| ≤ M + 1
  · have hcabs : |cutoff δ M r| ≤ 1 := by
      rw [abs_of_nonneg (cutoff_nonneg δ M r)]; exact cutoff_le_one δ M r
    have hexp : |Real.exp ((-y) * r)| ≤ Real.exp (y * (M + 1)) := by
      rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.mpr; have hr1 : r ≤ M + 1 :=
        (le_abs_self r).trans hr
      have hr2 : -(M + 1) ≤ r := by linarith [neg_abs_le r, hr]
      nlinarith [hy, hr1, hr2]
    have hphi : |φ r| ≤ Real.exp (y * (M + 1)) + 1 + y * (M + 1) := by
      have h1 : |φ r| ≤ |Real.exp ((-y) * r)| + 1 + y * |r| := by
        have habs : |y * r| = y * |r| := by rw [abs_mul, abs_of_pos hy]
        calc
          |φ r| = |(Real.exp ((-y) * r) - 1) + y * r| := rfl
          _ ≤ |Real.exp ((-y) * r) - 1| + |y * r| := abs_add_le _ _
          _ ≤ (|Real.exp ((-y) * r)| + 1) + y * |r| := by
            have hsub : |Real.exp ((-y) * r) - 1| ≤ |Real.exp ((-y) * r)| + 1 := by
              simpa [abs_one] using abs_sub (Real.exp ((-y) * r)) (1 : ℝ)
            rw [habs]; linarith
          _ = |Real.exp ((-y) * r)| + 1 + y * |r| := by ring
      have hyr : y * |r| ≤ y * (M + 1) := by gcongr
      linarith [h1, hexp]
    rw [abs_mul]
    calc |φ r| * |cutoff δ M r| ≤ |φ r| * 1 := by gcongr
      _ ≤ Cval := by simpa using hphi
  · have hzero : cutoff δ M r = 0 := cutoff_eq_zero_far (le_of_not_ge hr)
    have hCnonneg : 0 ≤ Cval := by positivity
    simp [hzero, hCnonneg]
private theorem phi_integrable_levy {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 < y) : Integrable
  (fun r : ℝ => phiKernel y r) (stableTriplet α hα).levyMeasure := by
  let T := stableTriplet α hα
  let φ : ℝ → ℝ := fun r => Real.exp ((-y) * r) - 1 + y * r
  change Integrable φ T.levyMeasure; have hTν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r :=
    stableTriplet_ae_nonneg hα; have hLK := T.integrable_levyLaplaceIntegrand hTν hy.le; have hI :
    Integrable ((Ioi (1 : ℝ)).indicator (fun r => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (stableTriplet_integrableOn_id_Ioi_one hα)
  have hae : (fun r => φ r) =ᵐ[T.levyMeasure] fun r => TauCeti.levyLaplaceIntegrand y r + y * ((Ioi
    (1 : ℝ)).indicator (fun r => r) r) := by
    filter_upwards [hTν] with r hr
    by_cases hr1 : r ≤ 1
    · have htr : Real.truncate 1 r = r := by
        rw [Real.truncate_of_abs_le (by rwa [abs_of_nonneg hr])]
      simp only [φ, TauCeti.levyLaplaceIntegrand_def, htr, indicator_of_notMem (show r ∉ Ioi (1 : ℝ)
        from not_lt.mpr hr1), mul_zero, add_zero]
    · have hrgt : 1 < r := lt_of_not_ge hr1
      have htr : Real.truncate 1 r = 0 := by
        rw [Real.truncate_of_lt_abs (by rwa [abs_of_nonneg hr])]
      simp only [φ, TauCeti.levyLaplaceIntegrand_def, htr, mul_zero, add_zero, indicator_of_mem
        (mem_Ioi.mpr hrgt)]
  exact (hLK.add (hI.const_mul y)).congr hae.symm
private theorem phi_T_int_bound {α : ℝ} (hα : α ∈ Ioo 1 2) {y δ M : ℝ} (hy : 0 < y) (hδpos : 0 < δ)
  (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hMpos : 0 < M) (hyδ : y * δ ≤ 1) : |(∫ r : ℝ, phiKernel y r
  ∂(stableTriplet α hα).levyMeasure) - ∫ r : ℝ, phiKernel y r * cutoff δ M r ∂(stableTriplet α
  hα).levyMeasure| ≤ y ^ 2 * (∫ r in Icc (-δ) δ, r ^ 2 ∂(stableTriplet α hα).levyMeasure) + y * (∫ r
  in Ioi M, r ∂(stableTriplet α hα).levyMeasure) := by
  let T := stableTriplet α hα
  let φ : ℝ → ℝ := fun r => Real.exp ((-y) * r) - 1 + y * r
  let Nδ : ℝ → ℝ := (Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2)
  let Ftail : ℝ → ℝ := (Ioi M).indicator (fun r : ℝ => r)
  let Cval : ℝ := Real.exp (y * (M + 1)) + 1 + y * (M + 1)
  change |(∫ r : ℝ, φ r ∂T.levyMeasure) - ∫ r : ℝ, φ r * cutoff δ M r ∂T.levyMeasure| ≤
    y ^ 2 * (∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure) +
      y * (∫ r in Ioi M, r ∂T.levyMeasure)
  have hφ_cont : Continuous φ := by unfold φ; fun_prop
  have hφ_int : Integrable φ T.levyMeasure := by
    have h := phi_integrable_levy hα hy
    simpa only [φ, T, phiKernel] using h
  have hcut_bound : ∀ r, |φ r * cutoff δ M r| ≤ Cval := by
    intro r; have h := phi_cutoff_bound (y := y) (δ := δ) (M := M) hy hM1 r; simpa only [φ, Cval]
      using h
  have hf_int : Integrable (fun r => φ r * cutoff δ M r) T.levyMeasure := by
    refine T.integrable_of_norm_le (C := Cval)
      ((hφ_cont.mul (cutoff_continuous δ M)).measurable.aestronglyMeasurable)
      (ae_of_all _ fun r => ?_) ?_
    · simpa [Real.norm_eq_abs] using hcut_bound r
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδpos)] with r hr
      have habs : |r| < δ / 2 := by simpa [Real.dist_eq] using hr
      simp [cutoff_eq_zero_near hδpos habs]
  have hN_int : Integrable Nδ T.levyMeasure := by
    refine T.integrable_min_one_sq.mono'
      ((by fun_prop : Measurable fun r : ℝ => r ^ 2).indicator measurableSet_Icc
        |>.aestronglyMeasurable) (ae_of_all _ fun r => ?_)
    by_cases hr : r ∈ Icc (-δ) δ
    · have habs : |r| ≤ δ := abs_le.mpr hr
      have hr2 : r ^ 2 ≤ 1 := by
        have h1 : |r| ≤ 1 := habs.trans hδ1
        nlinarith [sq_abs r, abs_nonneg r, h1]
      change ‖(Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2) r‖ ≤ min 1 (r ^ 2); rw [indicator_of_mem
        hr, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), min_eq_right hr2]
    · change ‖(Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2) r‖ ≤ min 1 (r ^ 2)
      rw [indicator_of_notMem hr, norm_zero]; exact le_min one_pos.le (sq_nonneg r)
  have hFtail_int : Integrable Ftail T.levyMeasure := by
    have hI : Integrable ((Ioi (1 : ℝ)).indicator (fun r => r)) T.levyMeasure :=
      (integrable_indicator_iff measurableSet_Ioi).2
        (stableTriplet_integrableOn_id_Ioi_one hα)
    refine hI.mono' ?_ (ae_of_all _ fun r => ?_)
    · change AEStronglyMeasurable ((Ioi M).indicator (fun r : ℝ => r)) T.levyMeasure
      exact (measurable_id.indicator measurableSet_Ioi).aestronglyMeasurable
    · change ‖Ftail r‖ ≤ (Ioi (1 : ℝ)).indicator (fun r => r) r
      by_cases hr : r ∈ Ioi M
      · have hr1 : r ∈ Ioi (1 : ℝ) := mem_Ioi.mpr (lt_trans hM1 (mem_Ioi.mp hr))
        rw [show Ftail r = r by simp [Ftail, indicator_of_mem hr]]
        rw [indicator_of_mem hr1]; have hrpos : 0 ≤ r := (lt_trans hMpos (mem_Ioi.mp hr)).le; rw
          [Real.norm_of_nonneg hrpos]
      · rw [show Ftail r = 0 by simp [Ftail, indicator_of_notMem hr], norm_zero]
        by_cases hr1 : r ∈ Ioi (1 : ℝ)
        · rw [indicator_of_mem hr1]
          linarith [mem_Ioi.mp hr1]
        · rw [indicator_of_notMem hr1]
  have hT_point : ∀ᵐ r ∂T.levyMeasure, |φ r - φ r * cutoff δ M r| ≤ y ^ 2 * Nδ r + y * Ftail r := by
    have h := phi_T_point_bound hα hy hδpos hδ1 hM1 hyδ
    simpa only [φ, T, Nδ, Ftail, phiKernel] using h
  have hN_eq : (∫ r, Nδ r ∂T.levyMeasure) = (∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure) := by
    change (∫ r, (Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2) r ∂T.levyMeasure) =
      ∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure
    exact integral_indicator (μ := T.levyMeasure) (f := fun r : ℝ => r ^ 2) measurableSet_Icc
  have hF_eq : (∫ r, Ftail r ∂T.levyMeasure) = (∫ r in Ioi M, r ∂T.levyMeasure) := by
    change (∫ r, (Ioi M).indicator (fun r : ℝ => r) r ∂T.levyMeasure) =
      ∫ r in Ioi M, r ∂T.levyMeasure
    exact integral_indicator (μ := T.levyMeasure) (f := fun r : ℝ => r) measurableSet_Ioi
  have hT_int_bound : |(∫ r, φ r ∂T.levyMeasure) - ∫ r, φ r * cutoff δ M r ∂T.levyMeasure| ≤ y ^ 2 *
    (∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure) + y * (∫ r in Ioi M, r ∂T.levyMeasure) := by
    have hdiff : Integrable (fun r => φ r - φ r * cutoff δ M r) T.levyMeasure :=
      hφ_int.sub hf_int
    have hrhs : Integrable (fun r => y ^ 2 * Nδ r + y * Ftail r) T.levyMeasure :=
      (hN_int.const_mul (y ^ 2)).add (hFtail_int.const_mul y)
    rw [← integral_sub hφ_int hf_int]
    calc |∫ r, (φ r - φ r * cutoff δ M r) ∂T.levyMeasure|
        ≤ ∫ r, ‖φ r - φ r * cutoff δ M r‖ ∂T.levyMeasure := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun r => φ r - φ r * cutoff δ M r)
      _ = ∫ r, |φ r - φ r * cutoff δ M r| ∂T.levyMeasure := by simp [Real.norm_eq_abs]
      _ ≤ ∫ r, (y ^ 2 * Nδ r + y * Ftail r) ∂T.levyMeasure :=
          integral_mono_ae hdiff.abs hrhs hT_point
      _ = y ^ 2 * (∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure) + y * (∫ r in Ioi M, r ∂T.levyMeasure)
        := by
          rw [integral_add (hN_int.const_mul _) (hFtail_int.const_mul _), integral_const_mul,
            integral_const_mul, hN_eq, hF_eq]
  exact hT_int_bound
private theorem phi_P_abs_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : AEMeasurable (X 0) P) (hX0int : Integrable (X 0) P)
  (hlower : ∀ᵐ ω ∂P, -1 ≤ X 0 ω) {B : ℕ → ℝ} (hB : ∀ n : ℕ, 0 < B n) {y δ M : ℝ} (hy : 0 < y) (hδpos
  : 0 < δ) (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ : y * δ ≤ 1) {n : ℕ} (hn : 1 ≤ B n) :
  |(∫ ω : Ω, phiKernel y (X 0 ω / B n) ∂P) - ∫ ω : Ω, phiKernel y (X 0 ω / B n) * cutoff δ M (X 0 ω
  / B n) ∂P| ≤ y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) + y * (∫ ω : Ω, (X
  0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P) := by
  let φ : ℝ → ℝ := fun r => Real.exp ((-y) * r) - 1 + y * r
  let Cval : ℝ := Real.exp (y * (M + 1)) + 1 + y * (M + 1)
  change |(∫ ω : Ω, φ (X 0 ω / B n) ∂P) -
      ∫ ω : Ω, φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n) ∂P| ≤
    y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) +
      y * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P)
  have hφ_cont : Continuous φ := by unfold φ; fun_prop
  have hcut_bound : ∀ r, |φ r * cutoff δ M r| ≤ Cval := by
    intro r; have h := phi_cutoff_bound (y := y) (δ := δ) (M := M) hy hM1 r; simpa only [φ, Cval]
      using h
  have hR_int (n : ℕ) : Integrable (fun ω : Ω => X 0 ω / B n) P :=
    hX0int.div_const _
  have hφR_int (n : ℕ) : Integrable (fun ω : Ω => φ (X 0 ω / B n)) P := by
    have hexp : Integrable (fun ω : Ω => Real.exp ((-y) * (X 0 ω / B n))) P := by
      refine Integrable.of_bound (by fun_prop) (Real.exp (y / B n)) ?_
      filter_upwards [hlower] with ω hlow; have hRlow : (-1) / B n ≤ X 0 ω / B n :=
        div_le_div_of_nonneg_right hlow (hB n).le
      have hsum : 0 ≤ y * (X 0 ω / B n + 1 / B n) := by
        apply mul_nonneg hy.le
        have hneg : (-1) / B n = -(1 / B n) := by ring
        linarith [hRlow]
      have hineq : (-y) * (X 0 ω / B n) ≤ y / B n := by
        have hEq : y / B n - (-y) * (X 0 ω / B n) = y * (X 0 ω / B n + 1 / B n) := by
          field_simp; ring
        linarith
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr hineq
    have h := (hexp.sub (integrable_const (1 : ℝ))).add ((hR_int n).const_mul y)
    refine h.congr ?_
    filter_upwards with ω
    have harg : (-y) * (X 0 ω / B n) = -(y * ((B n)⁻¹ * X 0 ω)) := by field_simp [(hB n).ne']
    change Real.exp ((-y) * (X 0 ω / B n)) - 1 + y * (X 0 ω / B n) = φ (X 0 ω / B n); unfold φ; rw
      [harg]
  have hfR_int (n : ℕ) : Integrable (fun ω : Ω => φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n)) P :=
    by
    refine Integrable.of_bound (C := Cval) ?_ (ae_of_all _ fun ω => ?_)
    · exact (((hφ_cont.mul (cutoff_continuous δ M)).measurable.comp_aemeasurable (hX.div_const (B
      n))).aestronglyMeasurable)
    · simpa [Real.norm_eq_abs] using hcut_bound (X 0 ω / B n)
  have hnearR_int (n : ℕ) : Integrable (fun ω : Ω => (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2) P
    := by
    refine Integrable.of_bound (C := δ ^ 2) ?_ (ae_of_all _ fun ω => ?_)
    · exact (((Real.measurable_truncate (δ * B n)).comp_aemeasurable hX).div_const (B n)
      |>.pow_const 2 |>.aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hle : |Real.truncate (δ * B n) (X 0 ω) / B n| ≤ δ := by
        rw [abs_div, abs_of_pos (hB n), div_le_iff₀ (hB n)]; simpa [mul_comm] using
          Real.abs_truncate_le
          (mul_nonneg hδpos.le (hB n).le) (X 0 ω)
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hfarR_int (n : ℕ) : Integrable (fun ω : Ω => (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1
    : ℝ)) (X 0 ω / B n))) P := by
    refine (hR_int n).norm.mono' ?_ ?_
    · exact ((hR_int n).aestronglyMeasurable.mul (((measurable_const.indicator
      measurableSet_Ioi).comp_aemeasurable (hX.div_const (B n))).aestronglyMeasurable))
    · filter_upwards with ω
      rw [norm_mul]
      have hle1 : ‖(Ioi M).indicator (fun _ : ℝ => (1 : ℝ)) (X 0 ω / B n)‖ ≤ 1 := by
        by_cases hmem : X 0 ω / B n ∈ Ioi M
        · rw [indicator_of_mem hmem]; norm_num
        · rw [indicator_of_notMem hmem]; norm_num
      exact mul_le_of_le_one_right (norm_nonneg _) hle1
  have hP_point_ae := phi_P_point_bound (X := X) (B := B) hB hlower hy hδpos hδ1 hM1 hyδ hn
  have hP_point_ae' : ∀ᵐ ω ∂P, |φ (X 0 ω / B n) - φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n)| ≤ y ^
    2 * (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 + y * ((X 0 ω / B n) * (Ioi M).indicator (fun _
    => (1 : ℝ)) (X 0 ω / B n)) := by
    simpa only [φ, phiKernel] using hP_point_ae
  rw [← integral_sub (hφR_int n) (hfR_int n)]; have hdiff : Integrable (fun ω : Ω => φ (X 0 ω / B n)
    - φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n)) P :=
    (hφR_int n).sub (hfR_int n)
  have hrhs : Integrable (fun ω : Ω => y ^ 2 * (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 + y * ((X
    0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)))) P :=
    ((hnearR_int n).const_mul (y ^ 2)).add ((hfarR_int n).const_mul y)
  calc |∫ ω : Ω, (φ (X 0 ω / B n) - φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n)) ∂P|
      ≤ ∫ ω : Ω, ‖φ (X 0 ω / B n) -
          φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n)‖ ∂P := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun ω : Ω => φ (X 0 ω / B n) - φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n))
    _ = ∫ ω : Ω, |φ (X 0 ω / B n) -
          φ (X 0 ω / B n) * cutoff δ M (X 0 ω / B n)| ∂P := by
        simp [Real.norm_eq_abs]
    _ ≤ ∫ ω : Ω, (y ^ 2 * (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 + y * ((X 0 ω / B n) * ((Ioi
      M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)))) ∂P :=
        integral_mono_ae hdiff.abs hrhs (hP_point_ae')
    _ = y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) +
          y * (∫ ω : Ω, (X 0 ω / B n) *
            ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P) := by
        rw [integral_add ((hnearR_int n).const_mul _) ((hfarR_int n).const_mul _),
          integral_const_mul, integral_const_mul]
private theorem phi_exists_good_parameters {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 < y) {ε : ℝ}
  (hε : 0 < ε) : ∃ δ M : ℝ, 0 < δ ∧ y * δ ≤ 1 ∧ δ ≤ 1 ∧ 1 < M ∧ 2 * y ^ 2 * (∫ r in Icc (-δ) δ, r ^
  2 ∂(stableTriplet α hα).levyMeasure) < ε / 8 ∧ y * (|(-(M * (scaledStableTriplet α hα M).drift))|
  + (∫ r in Ioi M, r ∂(stableTriplet α hα).levyMeasure)) < ε / 8 := by
  let T := stableTriplet α hα
  let L2 : ℝ → ℝ := fun δ => ∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure
  let Ltail : ℝ → ℝ := fun M => ∫ r in Ioi M, r ∂T.levyMeasure
  let Lmean : ℝ → ℝ := fun M => -(M * (scaledStableTriplet α hα M).drift)
  have hsec_zero := stableTriplet_tendsto_integral_sq_Icc_zero hα
  have htail_zero := stableTriplet_tendsto_integral_Ioi_id_atTop hα
  have hscale_zero := stableTriplet_tendsto_scale_drift_zero hα
  have hL2lim : Tendsto (fun δ => 2 * y ^ 2 * L2 δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (hsec_zero.const_mul (2 * y ^ 2))
    simpa [L2] using this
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
/-- **Laplace expansion of the generating-function defect.** Let `X 0, X 1, …` be independent
identically distributed real random variables with `X 0 ≥ -1` a.s. and mean `0`, and let the
normalized sums converge in distribution to the spectrally positive stable law of index `α` along
positive norming constants `B n → ∞`. Then
`n E[exp (-y X 0 / B n) - 1 + y X 0 / B n] → y ^ α` for every `y > 0`. -/
theorem tendsto_natCast_mul_integral_phi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) (hX0int : Integrable (X 0) P) (hmean : ∫ ω, X 0 ω ∂P = 0) (hlower : ∀ᵐ ω ∂P, -1 ≤ X
  0 ω) {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ} (hB : ∀ n : ℕ, 0 < B n) (hBtop : Tendsto B atTop
  atTop) (hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n)
  ∂P) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {y : ℝ} (hy : 0
  < y) : Tendsto (fun n : ℕ ↦ n * ∫ ω, (Real.exp ((-y) * (X 0 ω / B n)) - 1 + y * (X 0 ω / B n)) ∂P)
  atTop (𝓝 (y ^ α)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]; obtain ⟨δ, M, hδpos, hyδ,
    hδ1, hM1, hδerr, hMerr⟩ :=
    phi_exists_good_parameters hα hy hε
  have hMpos : 0 < M := lt_trans zero_lt_one hM1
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
    simpa [L2] using hsecond δ hδpos
  have hfar : Tendsto (fun n : ℕ => n * ∫ ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ))
    (X 0 ω / B n)) ∂P) atTop (𝓝 (Lmean M)) := by
    have h := phi_far_tendsto hindep hident hX0int hmean hlower hα hB hBtop hconvF hMpos hM1
    simpa [Lmean] using h
  have hcutlim := phi_cutoff_tendsto hindep hident hα hB hconvF hy hδpos hM1
  have hphi_int : (∫ r : ℝ, φ r ∂T.levyMeasure) = y ^ α := by
    have h := phi_integral_eq hα hy
    simpa only [φ, T] using h
  have hT_int_bound : |(∫ r : ℝ, φ r ∂T.levyMeasure) - ∫ r : ℝ, φ r * cutoff δ M r ∂T.levyMeasure| ≤
    y ^ 2 * L2 δ + y * Ltail M := by
    have h := phi_T_int_bound hα hy hδpos hδ1 hM1 hMpos hyδ
    simpa only [φ, T, L2, Ltail] using h
  have hP_abs_bound : ∀ (n : ℕ) (hn : 1 ≤ B n), |(∫ ω : Ω, φ (X 0 ω / B n) ∂P) - ∫ ω : Ω, φ (X 0 ω /
    B n) * cutoff δ M (X 0 ω / B n) ∂P| ≤ y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n)
    ^ 2 ∂P) + y * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P)
    := by
    intro n hn; have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst; have h :=
      phi_P_abs_bound hX hX0int hlower hB hy hδpos hδ1 hM1 hyδ hn; simpa only [φ] using h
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
  rw [Real.dist_eq, ← hphi_int]; change |(n : ℝ) * E - E0| < ε; linarith [hbound_n, hfc,
    hnear_final, hfar_final]
end TauCeti.Probability
