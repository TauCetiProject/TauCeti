/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Einstein
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Rescale
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Connected.Clopen

/-!
# Reduced volume of shrinking Einstein flows

Conformal change puts the reduced-volume integral on the fixed reference metric. The
exponential weight vanishes outside the finite-distance component of the basepoint. The
backward limit is the reference volume of this component times `(c / (2 π e))^(dim / 2)`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

section ChangeOfMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LindelofSpace M]
  {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {c T τ : ℝ} {p : M} {S : Set ℝ}

/-- The reduced volume of the Einstein flow is an integral over the fixed reference metric,
with the earlier conformal scale absorbed into the dimensional normalization. -/
theorem reducedVolume_einsteinFlow_eq_lintegral (hscale : 2 * c * (T - τ) < 1) :
    reducedVolume I (g₀.einsteinFlow c) S T p τ =
      ENNReal.ofReal (((1 - 2 * c * (T - τ)) / (4 * Real.pi * τ)) ^
        ((Module.finrank ℝ E : ℝ) / 2)) *
      ∫⁻ x : WithMetric g₀,
        EReal.exp (-reducedDistance I (g₀.einsteinFlow c) S T p x.ofWithMetric τ)
        ∂riemannianVolume I (WithMetric g₀) :=
  reducedVolume_eq_lintegral_of_rescale (sub_pos.2 hscale) (g₀.einsteinFlow_of_lt hscale)

end ChangeOfMeasure

variable {c T τ : ℝ}

private theorem einsteinFlow_backward_scale_pos (hc : 0 < c) (hT : 2 * c * T < 1)
    (hτ : 0 ≤ τ) : 2 * c * (T - τ) < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_self T hτ) (by positivity)) hT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {p : M}

variable
  (hreference : ∀ (x : M) (v : TangentSpace I x), g₀.inner x v v = ‖v‖ ^ 2)
  (hRic : ∀ x : M, letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨g₀.toRiemannianMetric⟩
    (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x))

include hreference hRic in
private theorem exp_neg_reducedDistance_einsteinFlow_eq (hc : 0 < c) (hT : 2 * c * T < 1)
    (hτ : 0 < τ) (q : M) :
    EReal.exp (-reducedDistance I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p q τ) =
      if edist p q < ⊤ then ENNReal.ofReal (Real.exp
        (-((edist p q).toReal ^ 2 / (2 * einsteinFlowReciprocalScaleIntegral c T (Real.sqrt τ)) +
          (Module.finrank ℝ E : ℝ) *
            (Real.sqrt τ - (1 - 2 * c * T) *
              einsteinFlowReciprocalScaleIntegral c T (Real.sqrt τ))) /
          (2 * Real.sqrt τ))) else 0 := by
  by_cases hpq : edist p q < ⊤
  · rw [ite_eq_left hpq, reducedDistance_einsteinFlow_of_pos hc hT hτ hpq hreference hRic,
      ← EReal.coe_neg, EReal.exp_coe, neg_div]
  · rw [ite_eq_right hpq, reducedDistance_eq_top_of_edist_eq_top (top_le_iff.mp (not_lt.mp hpq)),
      EReal.neg_top, EReal.exp_bot]

include hreference hRic in
/-- The reduced-volume weight is measurable on the reference metric of the Einstein flow. -/
theorem measurable_exp_neg_reducedDistance_einsteinFlow (hc : 0 < c) (hT : 2 * c * T < 1) :
    Measurable (fun x : WithMetric g₀ ↦ EReal.exp
      (-reducedDistance I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p x.ofWithMetric τ)) := by
  by_cases hτ : 0 < τ
  · simp_rw [exp_neg_reducedDistance_einsteinFlow_eq hreference hRic hc hT hτ]
    have hdist : Measurable (fun x : WithMetric g₀ ↦ (edist p x.ofWithMetric).toReal) :=
      (continuous_const.edist WithMetric.continuous_ofWithMetric).measurable.ennreal_toReal
    have hs : MeasurableSet (WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤ : Set (WithMetric g₀)) :=
      (Metric.isOpen_eball.preimage WithMetric.continuous_ofWithMetric).measurableSet
    have hset : {x : WithMetric g₀ | edist p x.ofWithMetric < ⊤} =
        WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤ := by
      ext x
      rw [mem_ofPred_eq, mem_preimage, Metric.mem_eball, edist_comm]
    apply Measurable.ite (hset ▸ hs)
    · fun_prop
    · exact measurable_const
  · simpa only [reducedDistance_eq_top_of_nonpos (not_lt.mp hτ), EReal.neg_top, EReal.exp_bot] using
      (measurable_const : Measurable (fun _ : WithMetric g₀ ↦ (0 : ℝ≥0∞)))

include hreference hRic in
private theorem exp_neg_reducedDistance_einsteinFlow_le_indicator (hc : 0 < c)
    (hT : 2 * c * T < 1) (hτ : 0 < τ) (x : WithMetric g₀) :
    EReal.exp (-reducedDistance I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p x.ofWithMetric τ) ≤
      ((WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤).indicator (fun _ ↦ (1 : ℝ≥0∞))) x := by
  have hb := Real.sqrt_pos.2 hτ
  rw [exp_neg_reducedDistance_einsteinFlow_eq hreference hRic hc hT hτ]
  by_cases hx : edist p x.ofWithMetric < ⊤
  · rw [ite_eq_left hx, indicator_of_mem (by
      simpa only [mem_preimage, Metric.mem_eball, edist_comm] using hx)]
    apply ENNReal.ofReal_le_one.mpr
    apply Real.exp_le_one_iff.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [neg_nonpos]
    have hW := einsteinFlowReciprocalScaleIntegral_pos hc hT hb
    have hscalar := sub_nonneg.mpr (mul_einsteinFlowReciprocalScaleIntegral_le hc hT hb.le)
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) hscalar)
  · rw [ite_eq_right hx]
    exact zero_le

include hreference hRic in
private theorem tendsto_exp_neg_reducedDistance_einsteinFlow_atTop (hc : 0 < c)
    (hT : 2 * c * T < 1) (x : WithMetric g₀) :
    Tendsto (fun τ ↦ EReal.exp
        (-reducedDistance I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p x.ofWithMetric τ))
      atTop (𝓝 (((WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) / 2)))) x)) := by
  by_cases hx : x ∈ WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤
  · have hd : edist p x.ofWithMetric < ⊤ := by
      simpa only [mem_preimage, Metric.mem_eball, edist_comm] using hx
    rw [indicator_of_mem hx]
    let L (τ : ℝ) := reducedDistance I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p x.ofWithMetric τ
    have hL : Tendsto L atTop (𝓝 (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : EReal)) :=
      tendsto_reducedDistance_einsteinFlow_atTop hc hT hd hreference hRic
    simpa only [Function.comp_def, ← EReal.coe_neg, EReal.exp_coe, neg_div] using
      ((ENNReal.continuous_exp.comp continuous_neg).tendsto _).comp hL
  · have hd : edist p x.ofWithMetric = ⊤ := by
      apply top_le_iff.mp
      exact not_lt.mp fun h ↦ hx (by
        simpa only [mem_preimage, Metric.mem_eball, edist_comm] using h)
    simpa only [indicator_of_notMem hx, reducedDistance_eq_top_of_edist_eq_top hd, EReal.neg_top,
      EReal.exp_bot] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))

variable [LindelofSpace M]

include hreference hRic in
/-- At positive backward time, the shrinking Einstein reduced volume integrates its explicit
arctangent kernel against reference volume restricted to the basepoint's finite-distance
component. Here `A = 1 - 2*c*T`, `b = √τ`, `W` is the integral of the reciprocal scale, and `n`
is the dimension. -/
theorem reducedVolume_einsteinFlow_eq_setLIntegral_eball_top (hc : 0 < c)
    (hT : 2 * c * T < 1) (hτ : 0 < τ) :
    let A := 1 - 2 * c * T
    let b := Real.sqrt τ
    let W := einsteinFlowReciprocalScaleIntegral c T b
    let n : ℝ := Module.finrank ℝ E
    reducedVolume I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p τ =
      ENNReal.ofReal (((1 - 2 * c * (T - τ)) / (4 * Real.pi * τ)) ^ (n / 2)) *
      ∫⁻ x in WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤,
        ENNReal.ofReal (Real.exp (-((edist p x.ofWithMetric).toReal ^ 2 / (2 * W) +
          n * (b - A * W)) / (2 * b))) ∂riemannianVolume I (WithMetric g₀) := by
  dsimp only
  rw [reducedVolume_einsteinFlow_eq_lintegral (einsteinFlow_backward_scale_pos hc hT hτ.le)]
  congr 1
  rw [← lintegral_indicator
    ((Metric.isOpen_eball.preimage WithMetric.continuous_ofWithMetric).measurableSet)]
  apply lintegral_congr
  intro x
  rw [exp_neg_reducedDistance_einsteinFlow_eq hreference hRic hc hT hτ]
  have hmem : x ∈ WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤ ↔ edist p x.ofWithMetric < ⊤ := by
    rw [mem_preimage, Metric.mem_eball, edist_comm]
  by_cases hx : x ∈ WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤
  · rw [ite_eq_left (hmem.mp hx), indicator_of_mem hx]
  · rw [ite_eq_right (mt hmem.mpr hx), indicator_of_notMem hx]

include hreference hRic in
private theorem tendsto_lintegral_exp_neg_reducedDistance_einsteinFlow_atTop (hc : 0 < c)
    (hT : 2 * c * T < 1) :
    Tendsto (fun τ ↦ ∫⁻ x : WithMetric g₀,
        EReal.exp (-reducedDistance I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p x.ofWithMetric τ)
        ∂riemannianVolume I (WithMetric g₀)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) / 2)) *
        riemannianVolume I (WithMetric g₀) (WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤))) := by
  let μ := riemannianVolume I (WithMetric g₀)
  let s : Set (WithMetric g₀) := WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤
  let a := ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) / 2))
  let K (τ : ℝ) (x : WithMetric g₀) := EReal.exp
    (-reducedDistance I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p x.ofWithMetric τ)
  have hs : MeasurableSet s :=
    (Metric.isOpen_eball.preimage WithMetric.continuous_ofWithMetric).measurableSet
  have hmeas (τ : ℝ) : Measurable (K τ) :=
    measurable_exp_neg_reducedDistance_einsteinFlow hreference hRic hc hT
  have hpoint (x : WithMetric g₀) : Tendsto (fun τ ↦ K τ x) atTop
      (𝓝 (s.indicator (fun _ ↦ a) x)) :=
    tendsto_exp_neg_reducedDistance_einsteinFlow_atTop hreference hRic hc hT x
  -- The component has finite volume: Bonnet–Myers gives compactness in dimension at least two;
  -- in dimension zero it is a point, and positive Einstein constant excludes dimension one.
  -- Split on the measure to avoid a separate component compactness argument in Lean.
  change Tendsto (fun τ ↦ ∫⁻ x, K τ x ∂μ) atTop (𝓝 (a * μ s))
  by_cases hfin : μ s = ⊤
  · have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [hfin, ENNReal.mul_top ha]
    apply tendsto_of_le_liminf_of_limsup_le _ le_top
    have hFatou := lintegral_liminf_le (μ := μ) (u := atTop) hmeas
    have hliminf (x : WithMetric g₀) := (hpoint x).liminf_eq
    simp_rw [hliminf] at hFatou
    simpa only [lintegral_indicator_const hs, hfin, ENNReal.mul_top ha] using hFatou
  · rw [← lintegral_indicator_const hs]
    refine tendsto_lintegral_filter_of_dominated_convergence (s.indicator fun _ ↦ 1)
      (Eventually.of_forall hmeas) ?_ ?_ (Eventually.of_forall hpoint)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      exact Eventually.of_forall
        (exp_neg_reducedDistance_einsteinFlow_le_indicator hreference hRic hc hT hτ)
    · simpa only [lintegral_indicator_const hs, one_mul] using hfin

private theorem tendsto_einsteinFlow_volume_normalization_atTop (hc : 0 < c) (r : ℝ) :
    Tendsto (fun τ : ℝ ↦ ENNReal.ofReal (((1 - 2 * c * (T - τ)) / (4 * Real.pi * τ)) ^ r))
      atTop (𝓝 (ENNReal.ofReal ((c / (2 * Real.pi)) ^ r))) := by
  have hratio : Tendsto (fun τ : ℝ ↦ (1 - 2 * c * (T - τ)) / (4 * Real.pi * τ))
      atTop (𝓝 (c / (2 * Real.pi))) := by
    have hsmall : Tendsto (fun τ : ℝ ↦ (1 - 2 * c * T) / τ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h := hsmall.const_add (2 * c)
    have hlimit : (2 * c + 0) / (4 * Real.pi) = c / (2 * Real.pi) := by ring
    rw [← hlimit]
    refine (h.div_const (4 * Real.pi)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    field_simp [Real.pi_ne_zero, hτ.ne']
    ring
  exact (ENNReal.continuous_ofReal.tendsto _).comp (hratio.rpow_const (Or.inl (by positivity)))

include hreference hRic in
/-- The backward limit of normalized reduced volume for a shrinking Einstein metric is
`(c / (2 π e))^(dim / 2)` times the reference volume of the basepoint's finite-distance
component, with the limit taken in `ℝ≥0∞`. -/
theorem tendsto_reducedVolume_einsteinFlow_atTop (hc : 0 < c) (hT : 2 * c * T < 1) :
    Tendsto (fun τ ↦ reducedVolume I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p τ) atTop
      (𝓝 (ENNReal.ofReal ((c / (2 * Real.pi * Real.exp 1)) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        riemannianVolume I (WithMetric g₀) (WithMetric.ofWithMetric ⁻¹' Metric.eball p ⊤))) := by
  let r : ℝ := (Module.finrank ℝ E : ℝ) / 2
  have ha : ENNReal.ofReal ((c / (2 * Real.pi)) ^ r) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
  have hconst : ENNReal.ofReal ((c / (2 * Real.pi)) ^ r) * ENNReal.ofReal (Real.exp (-r)) =
      ENNReal.ofReal ((c / (2 * Real.pi * Real.exp 1)) ^ r) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_one_rpow, Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by positivity), div_div]
  have h := ENNReal.Tendsto.mul (tendsto_einsteinFlow_volume_normalization_atTop (T := T) hc r)
    (Or.inl ha)
    (tendsto_lintegral_exp_neg_reducedDistance_einsteinFlow_atTop (p := p) hreference hRic hc hT)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [neg_div, ← mul_assoc, hconst] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  exact (reducedVolume_einsteinFlow_eq_lintegral
    (einsteinFlow_backward_scale_pos hc hT hτ.le)).symm

include hreference hRic in
/-- On a preconnected shrinking Einstein manifold the backward reduced-volume limit uses the
whole reference volume, so it is independent of the basepoint and the regular terminal time. -/
theorem tendsto_reducedVolume_einsteinFlow_atTop_of_preconnectedSpace [PreconnectedSpace M]
    (hc : 0 < c) (hT : 2 * c * T < 1) :
    Tendsto (fun τ ↦ reducedVolume I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p τ) atTop
      (𝓝 (ENNReal.ofReal ((c / (2 * Real.pi * Real.exp 1)) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        riemannianVolume I (WithMetric g₀) univ)) := by
  have hball : Metric.eball p ⊤ = univ :=
    Metric.isClopen_eball_top.eq_univ ⟨p, Metric.mem_eball_self ENNReal.zero_lt_top⟩
  simpa only [hball, preimage_univ] using
    (tendsto_reducedVolume_einsteinFlow_atTop (p := p) hreference hRic hc hT)

end TauCeti.Manifold
