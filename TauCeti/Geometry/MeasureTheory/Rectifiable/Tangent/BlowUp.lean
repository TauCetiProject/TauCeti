/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.ApproximateTangentSpace
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.CompactlySupported
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Topology.Algebra.Order.Field

/-!
# Blow-ups of rectifiable sets

The restriction of normalized Hausdorff measure to a countably rectifiable set with locally
finite measure has a multiplicity-one approximate tangent space almost everywhere. The
blow-ups converge against every compactly supported continuous test function. On a
bi-Lipschitz patch the area formula reduces this to differentiation of the chart and
Lebesgue differentiation of its Jacobian times the indicator of the parameter domain.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §11, in particular Theorem 11.6.
-/

public section

open Filter Function Metric Module MeasureTheory Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ}

/-- The parameter space of a rectifiable chart. -/
local notation "U" => EuclideanSpace ℝ (Fin k)

private lemma volume_blowUp {a : U} {r : ℝ} (hr : 0 < r) :
    (volume : Measure U).blowUp k a r = volume := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume k]
  exact Measure.blowUp_euclideanHausdorffMeasure hr

private lemma tendsto_rescaled_weight {w : U → ℝ} {a : U}
    (hw : Tendsto (fun r ↦ ⨍ u in closedBall a r, ‖w u - w a‖) (𝓝[>] 0) (𝓝 0))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun r : ℝ ↦ ∫ u in closedBall (0 : U) R, ‖w (a + r • u) - w a‖)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (hw.comp (by simpa only [mul_comm] using tendsto_const_mul_nhdsGT_zero hR :
    Tendsto (fun r : ℝ ↦ r * R) (𝓝[>] 0) (𝓝[>] 0))).const_mul
    (volume.real (closedBall (0 : U) R))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let g : U → ℝ := fun u ↦ ‖w (a + r • u) - w a‖
  have hpre : (fun u : U ↦ r • u + a) ⁻¹' closedBall a (r * R) = closedBall 0 R := by
    ext u
    simp [dist_eq_norm, norm_smul, abs_of_pos hr, mul_le_mul_iff_of_pos_left hr]
  have heq : ∫ u in closedBall (0 : U) R, g u =
      (r ^ k)⁻¹ * ∫ y in closedBall a (r * R), ‖w y - w a‖ := by
    have he : ((volume : Measure U).restrict (closedBall a (r * R))).blowUp k a r =
        volume.restrict (closedBall 0 R) := by
      rw [Measure.blowUp_restrict hr.ne', hpre, volume_blowUp hr]
    rw [← he, Measure.integral_blowUp hr, smul_eq_mul]
    simp [g, smul_smul, hr.ne']
  have hvol : volume.real (closedBall a (r * R)) =
      r ^ k * volume.real (closedBall (0 : U) R) := by
    simp [measureReal_def, Measure.addHaar_closedBall_mul volume a hr.le hR.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hn : volume.real (closedBall (0 : U) R) ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos volume 0 hR).ne' measure_closedBall_lt_top.ne).ne'
  simp only [Function.comp_apply]
  rw [heq, setAverage_eq, smul_eq_mul, hvol]
  field_simp [hr.ne', hn]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma chart_support {f : U → V} {A : Set U} {L : ℝ≥0}
    (hi : AntilipschitzWith L (A.domRestrict f)) {a : U} (ha : a ∈ A)
    (φ : C_c(V, ℝ)) {D : ℝ} (hD : tsupport φ ⊆ closedBall 0 D)
    {r : ℝ} (hr : 0 < r) {u : U} (hu : a + r • u ∈ A)
    (hφ : φ (r⁻¹ • (f (a + r • u) - f a)) ≠ 0) :
    ‖u‖ ≤ (L : ℝ) * D := by
  have h := hi.le_mul_dist ⟨a + r • u, hu⟩ ⟨a, ha⟩
  have h' := hD (subset_tsupport φ hφ)
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    inv_mul_le_iff₀ hr] at h'
  simp only [Subtype.dist_eq, dist_eq_norm, Set.domRestrict_apply,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at h
  apply le_of_mul_le_mul_left _ hr
  calc
    r * ‖u‖ ≤ (L : ℝ) * ‖f (a + r • u) - f a‖ := h
    _ ≤ (L : ℝ) * (r * D) := by gcongr
    _ = r * ((L : ℝ) * D) := by ring

private lemma chart_integral_blowUp {f : U → V} {A : Set U} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hA : MeasurableSet A)
    (hi : AntilipschitzWith L (A.domRestrict f)) {a : U} (ha : a ∈ A)
    (φ : C_c(V, ℝ)) {D R : ℝ} (hD : tsupport φ ⊆ closedBall 0 D) (hR : (L : ℝ) * D ≤ R)
    {r : ℝ} (hr : 0 < r) :
    ∫ y, φ y ∂(μHE[k].restrict (f '' A)).blowUp k (f a) r =
      ∫ u in closedBall (0 : U) R, A.indicator (fun v ↦ (fderiv ℝ f v).normDet) (a + r • u) *
        φ (r⁻¹ • (f (a + r • u) - f a)) := by
  let g : U → ℝ := fun v ↦ A.indicator (fun z ↦ (fderiv ℝ f z).normDet) v *
    φ (r⁻¹ • (f v - f a))
  have harea := hf.integral_image_eq_integral_normDet_fderiv_smul hA
    (injOn_iff_injective.mpr hi.injective) (fun y ↦ φ (r⁻¹ • (y - f a)))
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at harea
  have hg : ∫ v, g v = ∫ v in A,
      (fderiv ℝ f v).normDet * φ (r⁻¹ • (f v - f a)) := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    exact ae_of_all _ fun _ ↦ by simp [g, indicator_mul_left]
  calc
    _ = (r ^ k)⁻¹ * ∫ v, g v := by
      rw [Measure.integral_blowUp hr, harea, hg, smul_eq_mul]
    _ = ∫ u, g (a + r • u) := by
      conv_rhs => rw [← volume_blowUp (a := a) hr]
      rw [Measure.integral_blowUp hr, smul_eq_mul]
      simp [smul_smul, hr.ne']
    _ = _ := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_).symm
      by_cases huA : a + r • u ∈ A
      · have hφ : φ (r⁻¹ • (f (a + r • u) - f a)) = 0 := by
          by_contra hne
          exact hu (mem_closedBall_zero_iff.mpr ((chart_support hi ha φ hD hr huA hne).trans hR))
        simp [g, hφ]
      · simp [g, huA]

omit [FiniteDimensional ℝ V] in
private lemma tendsto_integral_rescaled_chart {f : U → V} {a : U} {B : U →L[ℝ] V}
    (hd : HasFDerivAt f B a) (hfm : Measurable f)
    {w : U → ℝ} (hwm : Measurable w) {J : ℝ} (hJ : ∀ u, ‖w u‖ ≤ J)
    (hw : Tendsto (fun r ↦ ⨍ u in closedBall a r, ‖w u - w a‖) (𝓝[>] 0) (𝓝 0))
    (φ : C_c(V, ℝ)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun r : ℝ ↦ ∫ u in closedBall (0 : U) R, w (a + r • u) *
        φ (r⁻¹ • (f (a + r • u) - f a))) (𝓝[>] 0)
      (𝓝 (∫ u in closedBall (0 : U) R, w a * φ (B u))) := by
  let ν := (volume : Measure U).restrict (closedBall 0 R)
  let F (r : ℝ) (u : U) := φ (r⁻¹ • (f (a + r • u) - f a))
  let C := ‖φ.toBoundedContinuousFunction‖
  have hf (r : ℝ) : Measurable (F r) := by
    have hφm : Measurable φ := φ.continuous.measurable
    unfold F
    fun_prop
  have hφ (v : V) : ‖φ v‖ ≤ C := φ.toBoundedContinuousFunction.norm_coe_le_norm v
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hlim : Tendsto (fun r ↦ ∫ u, w a * F r u ∂ν) (𝓝[>] 0)
      (𝓝 (∫ u, w a * φ (B u) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖w a‖ * C)
      (.of_forall fun r ↦ ((hf r).const_mul _).aestronglyMeasurable)
      (.of_forall fun r ↦ ae_of_all _ fun u ↦ by
        rw [norm_mul]; gcongr; exact hφ _) (integrable_const _) (ae_of_all _ fun u ↦ ?_)
    have hline : HasDerivAt (fun t : ℝ ↦ a + t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u |>.const_add a
    have hd' : HasFDerivAt f B (a + (0 : ℝ) • u) := by simpa using hd
    have ht := (hd'.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
    simpa only [Function.comp_apply, add_zero, zero_add, zero_smul, F,
      CompactlySupportedContinuousMap.coe_toContinuousMap] using
      ((φ.continuous.tendsto (B u)).comp ht).const_mul (w a)
  refine hlim.congr_dist (squeeze_zero'
    (g := fun r : ℝ ↦ C * ∫ u, ‖w (a + r • u) - w a‖ ∂ν)
    (.of_forall fun _ ↦ dist_nonneg) ?_ ?_)
  · refine .of_forall fun r ↦ ?_
    have hum : Measurable (fun u : U ↦ w (a + r • u)) := hwm.comp (by fun_prop)
    have hwint : Integrable (fun u ↦ w (a + r • u) * F r u) ν :=
      Integrable.of_bound (hum.mul (hf r)).aestronglyMeasurable (J * C)
        (ae_of_all _ fun u ↦ by
          rw [norm_mul]
          exact mul_le_mul (hJ _) (hφ _) (norm_nonneg _) ((norm_nonneg (w a)).trans (hJ a)))
    have hconst : Integrable (fun u ↦ w a * F r u) ν :=
      Integrable.of_bound ((hf r).const_mul _).aestronglyMeasurable (‖w a‖ * C)
        (ae_of_all _ fun _ ↦ by rw [norm_mul]; gcongr; exact hφ _)
    rw [dist_comm, dist_eq_norm, ← integral_sub hwint hconst]
    have hdif : Integrable (fun u ↦ C * ‖w (a + r • u) - w a‖) ν :=
      Integrable.of_bound (((hum.sub measurable_const).norm.const_mul C).aestronglyMeasurable)
        (C * (J + ‖w a‖)) (ae_of_all _ fun u ↦ by
          rw [norm_mul, norm_norm, Real.norm_of_nonneg (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (hJ _) le_rfl)) (norm_nonneg _))
    rw [← integral_const_mul C]
    refine norm_integral_le_of_norm_le hdif (ae_of_all _ fun u ↦ ?_)
    rw [← sub_mul, norm_mul, mul_comm C]
    gcongr
    exact hφ _
  · simpa using (tendsto_rescaled_weight hw hR).const_mul C

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma chart_weight_norm_le {f : U → V} {K : ℝ≥0} (hf : LipschitzWith K f)
    (A : Set U) (u : U) :
    ‖A.indicator (fun v ↦ (fderiv ℝ f v).normDet) u‖ ≤ (K : ℝ) ^ k := by
  by_cases hu : u ∈ A
  · simpa [hu, Real.norm_of_nonneg (LinearMap.normDet_nonneg _)] using
      hf.lipschitzOnWith.normDet_fderiv_le (univ_mem : (univ : Set U) ∈ 𝓝 u)
  · simp [hu, pow_nonneg K.coe_nonneg]

private lemma chart_hasApproxTangentSpace {f : U → V} {A : Set U} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hA : MeasurableSet A)
    (hi : AntilipschitzWith L (A.domRestrict f)) {a : U} (ha : a ∈ A)
    (hd : DifferentiableAt ℝ f a) (hJ : (fderiv ℝ f a).normDet ≠ 0)
    (hw : Tendsto (fun r ↦ ⨍ u in closedBall a r,
      ‖A.indicator (fun v ↦ (fderiv ℝ f v).normDet) u - (fderiv ℝ f a).normDet‖)
      (𝓝[>] 0) (𝓝 0)) :
    (μHE[k].restrict (f '' A)).HasApproxTangentSpace (f a) (fderiv ℝ f a).range 1 := by
  let B := fderiv ℝ f a
  have hB : Injective B := (B.toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hJ
  have hdim : finrank ℝ B.range = k :=
    (LinearMap.finrank_range_of_inj hB).trans finrank_euclideanSpace_fin
  let w := A.indicator (fun v ↦ (fderiv ℝ f v).normDet)
  have hwa : w a = B.normDet := indicator_of_mem ha _
  refine ⟨one_ne_zero, fun φ ↦ ?_⟩
  have hdim' : finrank ℝ (fderiv ℝ f a).range = k := hdim
  simp only [NNReal.coe_one, one_mul, hdim']
  obtain ⟨D, hD⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : V)
  obtain ⟨L', hL'⟩ := B.antilipschitz_of_injective_of_isClosed_range hB
    B.range.isClosed_of_finiteDimensional
  let R := max 1 (max ((L : ℝ) * D) ((L' : ℝ) * D))
  have hR : 0 < R := one_pos.trans_le (le_max_left _ _)
  have hRchart : (L : ℝ) * D ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRlinear : (L' : ℝ) * D ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hw' : Tendsto (fun r ↦ ⨍ u in closedBall a r, ‖w u - w a‖) (𝓝[>] 0) (𝓝 0) := by
    rw [hwa]
    exact hw
  have hlim := tendsto_integral_rescaled_chart (hd.hasFDerivAt : HasFDerivAt f B a)
    hf.continuous.measurable ((measurable_normDet_fderiv f).indicator hA)
    (chart_weight_norm_le hf A) hw' φ hR
  have htgt : (∫ u in closedBall (0 : U) R, w a * φ (B u)) =
      ∫ y, φ y ∂μHE[k].restrict (B.range : Set V) := by
    have harea := B.lipschitzWith.integral_image_eq_integral_normDet_fderiv_smul
      MeasurableSet.univ hB.injOn φ
    simp only [image_univ, ← B.range_toLinearMap, ← LinearMap.coe_range, ContinuousLinearMap.fderiv,
      finrank_euclideanSpace_fin, Measure.restrict_univ, smul_eq_mul] at harea
    rw [hwa, harea]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
    by_cases h : φ (B u) = 0
    · simp [h]
    have h₁ : ‖B u‖ ≤ D := mem_closedBall_zero_iff.mp (hD (subset_tsupport φ h))
    have h₂ : ‖u‖ ≤ (L' : ℝ) * ‖B u‖ := by
      simpa [dist_zero_right] using hL'.le_mul_dist u 0
    have huR : ‖u‖ ≤ R := h₂.trans ((mul_le_mul_of_nonneg_left h₁ L'.coe_nonneg).trans hRlinear)
    exact (hu (mem_closedBall_zero_iff.mpr huR)).elim
  rw [← htgt]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (chart_integral_blowUp hf hA hi ha φ hD hRchart hr).symm

private lemma tendsto_blowUp_integral_zero {T : Set V} {x : V}
    [IsLocallyFiniteMeasure (μHE[k].restrict T)]
    (hT : Tendsto (fun r ↦ μHE[k] (T ∩ closedBall x r) /
      volume (closedBall (0 : U) r)) (𝓝[>] 0) (𝓝 0))
    (φ : C_c(V, ℝ)) :
    Tendsto (fun r ↦ ∫ y, φ y ∂(μHE[k].restrict T).blowUp k x r)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D₀, hD₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : V)
  let D := max D₀ 1
  have hD : 0 < D := one_pos.trans_le (le_max_right _ _)
  have hsupp : support φ ⊆ closedBall 0 D :=
    (subset_tsupport φ).trans (hD₀.trans (closedBall_subset_closedBall (le_max_left _ _)))
  let ω := volume (closedBall (0 : U) D)
  have hω : ω < ∞ := measure_closedBall_lt_top
  have hlim : Tendsto (fun r ↦ (μHE[k].restrict T).blowUp k x r (closedBall 0 D))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul
      (hT.comp (by simpa only [mul_comm] using tendsto_const_mul_nhdsGT_zero hD :
        Tendsto (fun r : ℝ ↦ r * D) (𝓝[>] 0) (𝓝[>] 0))) (a := ω) (Or.inr hω.ne)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [Function.comp_apply]
    rw [Measure.blowUp_apply_closedBall hr, Measure.restrict_apply measurableSet_closedBall,
      Measure.addHaar_closedBall_mul volume (0 : U) hr.le hD.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hr.le, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr hω.ne) (Or.inl (by finiteness))]
    have hω0 : ω ≠ 0 := (measure_closedBall_pos volume 0 hD).ne'
    have hcancel : ω * ω⁻¹ = 1 := ENNReal.mul_inv_cancel hω0 hω.ne
    simp only [← ENNReal.inv_pow]
    rw [inter_comm T]
    calc
      _ = (ω * ω⁻¹) * ((ENNReal.ofReal r ^ k)⁻¹ * μHE[k] (closedBall x (r * D) ∩ T)) := by
        ac_rfl
      _ = _ := by rw [hcancel, one_mul]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by
      simpa only [ENNReal.toReal_zero, mul_zero, Function.comp_apply, measureReal_def] using
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_mul
          ‖φ.toBoundedContinuousFunction‖)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let ν := (μHE[k].restrict T).blowUp k x r
  have : IsLocallyFiniteMeasure ν := Measure.isLocallyFiniteMeasure_blowUp hr
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hy ↦ notMem_support.mp (fun h ↦ hy (hsupp h)))]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    (fun y _ ↦ φ.toBoundedContinuousFunction.norm_coe_le_norm y)

private lemma restrict_hasApproxTangentSpace_of_patch {S T : Set V}
    [IsLocallyFiniteMeasure (μHE[k].restrict S)] (hT : MeasurableSet T) (hTS : T ⊆ S) {x : V}
    {P : Submodule ℝ V} (hP : finrank ℝ P = k)
    (h : (μHE[k].restrict T).HasApproxTangentSpace x P 1)
    (hzero : Tendsto (fun r ↦ μHE[k] ((S \ T) ∩ closedBall x r) /
      volume (closedBall (0 : U) r)) (𝓝[>] 0) (𝓝 0)) :
    (μHE[k].restrict S).HasApproxTangentSpace x P 1 := by
  have : IsLocallyFiniteMeasure (μHE[k].restrict T : Measure V) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.restrict_mono_set _ hTS)
  have : IsLocallyFiniteMeasure (μHE[k].restrict (S \ T) : Measure V) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.restrict_mono_set _ sdiff_subset)
  have hsplit : (μHE[k].restrict T : Measure V) + μHE[k].restrict (S \ T) =
      μHE[k].restrict S := by
    simpa only [Measure.restrict_restrict hT, Measure.restrict_restrict hT.compl,
      inter_eq_left.mpr hTS, sdiff_eq_compl_inter] using
      (Measure.restrict_add_restrict_compl (μ := (μHE[k] : Measure V).restrict S) hT)
  refine ⟨one_ne_zero, fun φ ↦ ?_⟩
  simpa only [hP, add_zero] using
    ((h.tendsto_integral φ).add (tendsto_blowUp_integral_zero hzero φ)).congr'
      (by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        rw [hP, ← hsplit, Measure.blowUp_add]
        have := Measure.isLocallyFiniteMeasure_blowUp (μ := μHE[k].restrict T) (x := x)
          (k := k) hr
        have := Measure.isLocallyFiniteMeasure_blowUp (μ := μHE[k].restrict (S \ T)) (x := x)
          (k := k) hr
        exact (integral_add_measure φ.integrable φ.integrable).symm)

private lemma ae_hasApproxTangentSpace_image {A : Set U} {f : U → V} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hA : MeasurableSet A)
    (hi : AntilipschitzWith L (A.domRestrict f)) :
    ∀ᵐ x ∂μHE[k], x ∈ f '' A → ∃ P : Submodule ℝ V, finrank ℝ P = k ∧
      (μHE[k].restrict (f '' A)).HasApproxTangentSpace x P 1 := by
  let w : U → ℝ := A.indicator (fun a ↦ (fderiv ℝ f a).normDet)
  have hwm := (measurable_normDet_fderiv f).indicator hA
  have hw : LocallyIntegrable w volume :=
    (memLp_top_of_bound hwm.aestronglyMeasurable ((K : ℝ) ^ k)
      (ae_of_all _ (chart_weight_norm_le hf A))).locallyIntegrable le_top
  have hgood : ∀ᵐ x ∂μHE[k], x ∈ f '' A → ∃ a ∈ A, f a = x ∧
      DifferentiableAt ℝ f a ∧ Tendsto (fun r ↦ ⨍ u in closedBall a r, ‖w u - w a‖)
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [finrank_euclideanSpace_fin] using
      (hf.lipschitzOnWith (s := A)).ae_euclideanHausdorffMeasure_exists_of_addHaar volume
        (p := fun a ↦ DifferentiableAt ℝ f a ∧
          Tendsto (fun r ↦ ⨍ u in closedBall a r, ‖w u - w a‖) (𝓝[>] 0) (𝓝 0))
        (by
          filter_upwards [hf.ae_differentiableAt,
            IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hw]
            with a hd hw _
          exact ⟨hd, hw⟩)
  have hbad : ∀ᵐ x ∂μHE[k], x ∉ f '' {a | (fderiv ℝ f a).normDet = 0} := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq, finrank_euclideanSpace_fin] using
      hf.euclideanHausdorffMeasure_image_setOf_normDet_fderiv_eq_zero
  filter_upwards [hgood, hbad] with x hx hxJ hxA
  obtain ⟨a, ha, rfl, hd, hw⟩ := hx hxA
  have hJ : (fderiv ℝ f a).normDet ≠ 0 := fun he ↦ hxJ ⟨a, he, rfl⟩
  have hinj := ((fderiv ℝ f a).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hJ
  exact ⟨_, (LinearMap.finrank_range_of_inj hinj).trans finrank_euclideanSpace_fin,
    chart_hasApproxTangentSpace hf hA hi ha hd hJ (by simpa only [w, indicator_of_mem ha] using hw)⟩

private lemma ae_existsUnique_hasApproxTangentSpace_of_nullMeasurableSet {S : Set V}
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict S)] :
    ∀ᵐ x ∂μHE[k].restrict S, ∃! P : Submodule ℝ V, finrank ℝ P = k ∧
      (μHE[k].restrict S).HasApproxTangentSpace x P 1 := by
  obtain ⟨A, f, K, L, hAm, hTm, hbi, _, hsub, hcov⟩ :=
    hS.exists_disjoint_measurable_bilipschitz_cover hSm
  have hpatch (n : ℕ) := ae_hasApproxTangentSpace_image (hbi n).1 (hAm n) (hbi n).2
  have hzero (n : ℕ) := by
    let : IsLocallyFiniteMeasure (μHE[k].restrict (S \ f n '' A n) : Measure V) :=
      Measure.isLocallyFiniteMeasure_of_le (Measure.restrict_mono_set _ sdiff_subset)
    exact ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div_of_isLocallyFiniteMeasure k
      (hSm.diff (hTm n).nullMeasurableSet)
  apply (ae_restrict_iff'₀ hSm).2
  filter_upwards [hcov.symm.subset, ae_all_iff.2 hpatch, ae_all_iff.2 hzero] with x hx hpat hz hxS
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hx hxS)
  obtain ⟨P, hdim, hP⟩ := hpat n hn
  have h := restrict_hasApproxTangentSpace_of_patch (hTm n) (hsub n) hdim hP
    (hz n (fun h ↦ h.2 hn))
  exact ⟨P, ⟨hdim, h⟩, fun Q hQ ↦ (hQ.2.unique h).1⟩

/-- On a countably rectifiable set with locally finite normalized Hausdorff measure, the blow-ups
of the restricted measure converge almost everywhere to normalized Hausdorff measure on the
unique tangent plane of dimension `k`. -/
theorem CountablyRectifiable.ae_existsUnique_hasApproxTangentSpace {S : Set V}
    (hS : CountablyRectifiable k S) [IsLocallyFiniteMeasure (μHE[k].restrict S)] :
    ∀ᵐ x ∂μHE[k].restrict S, ∃! P : Submodule ℝ V, finrank ℝ P = k ∧
      (μHE[k].restrict S).HasApproxTangentSpace x P 1 := by
  let μ : Measure V := μHE[k]
  let M := toMeasurable μ S
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hμ : (μHE[k] : Measure V).restrict M = μHE[k].restrict S := by
    apply Measure.restrict_toMeasurable_of_cover (v := fun n : ℕ ↦ closedBall (0 : V) n)
    · rw [iUnion_closedBall_nat]
      exact subset_univ _
    · intro n
      rw [inter_comm, ← Measure.restrict_apply measurableSet_closedBall]
      exact measure_closedBall_lt_top.ne
  -- The measurable hull has the same restricted measure and is covered by the same charts.
  obtain ⟨A, f, hA, hbi, hcov⟩ := hS.exists_bilipschitz_cover
  have hC : MeasurableSet (⋃ n, f n '' A n) := by
    refine MeasurableSet.iUnion fun n ↦ ?_
    obtain ⟨K, L, hf, hi⟩ := hbi n
    exact (hA n).image_of_continuousOn_injOn hf.continuous.continuousOn
      (injOn_iff_injective.mpr hi.injective)
  have hMrect : CountablyRectifiable k M := by
    refine countablyRectifiable_iff_exists_bilipschitz_cover.mpr ⟨A, f, hA, hbi, ?_⟩
    simpa only [Measure.restrict_apply hC.compl, sdiff_eq_compl_inter] using
      (congrArg (fun ν : Measure V ↦ ν (⋃ n, f n '' A n)ᶜ) hμ).trans
        (by simpa only [Measure.restrict_apply hC.compl, sdiff_eq_compl_inter] using hcov)
  have : IsLocallyFiniteMeasure (μHE[k].restrict M) := hμ.symm ▸ ‹_›
  simpa only [hμ] using
    ae_existsUnique_hasApproxTangentSpace_of_nullMeasurableSet hMrect hM.nullMeasurableSet

end TauCeti
