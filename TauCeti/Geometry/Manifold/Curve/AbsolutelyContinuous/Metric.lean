/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Curve.AbsolutelyContinuous
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.Topology.Order.Interval.Basic

/-!
# Length integrands of locally absolutely continuous curves are integrable

Let `g` be a continuous nondegenerate metric of any signature on a manifold and let `γ` be a locally
absolutely continuous curve on an interval `s`. The function `t ↦ g(γ'(t), γ'(t))`, with the junk
value `0` where `γ` is not differentiable, need not be locally integrable, but functions of it of
square root growth are, such as `√|g(γ', γ')|` and `√(-g(γ', γ'))`. In a chart `g(γ', γ')` is the
chart metric, which is continuous along the curve, evaluated on the derivative of an absolutely
continuous function. This derivative is integrable, also in infinite dimensions, where the curve
need not be differentiable almost everywhere. In particular length integrals over compact intervals
are finite.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_curveVelocity_eq_chartMetric`: the square of
  the velocity in a chart.
* `locallyIntegrableOn_comp_apply_curveVelocity` and `intervalIntegrable_comp_apply_curveVelocity`,
  in the namespace `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn`: integrability.
-/

public section

open MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {γ : ℝ → M} {s : Set ℝ} {a b t : ℝ}

/-- At a parameter where the curve `γ` is continuous, with value in the chart at `x₀`, the square of
its velocity is the square, for the chart metric at `x₀`, of the derivative of `γ` read in this
chart. If `γ` is not differentiable there, both sides are `0`. -/
theorem ContMDiffNondegenerateMetric.apply_curveVelocity_eq_chartMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {x₀ : M} (hc : ContinuousAt γ t)
    (hsrc : γ t ∈ (extChartAt I x₀).source) :
    g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) =
      g.chartMetric x₀ (extChartAt I x₀ (γ t)) (deriv (extChartAt I x₀ ∘ γ) t)
        (deriv (extChartAt I x₀ ∘ γ) t) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hsrc' : γ t ∈ (chartAt H x₀).source := by rwa [extChartAt_source] at hsrc
  by_cases hd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t
  · have hv : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ (γ t)
        (curveVelocity I γ t) = deriv (extChartAt I x₀ ∘ γ) t := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt hsrc',
        deriv_comp_curve (mdifferentiableAt_extChartAt hsrc') hd]
      exact ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).trans
        (NormedSpace.fromTangentSpace_apply _ _)).symm
    rw [g.apply_eq_chartMetric_continuousLinearMapAt hsrc, hv]
  · have hd' : ¬DifferentiableAt ℝ (extChartAt I x₀ ∘ γ) t := fun h ↦
      hd ((mdifferentiableAt_iff_target_of_mem_source hsrc').2 ⟨hc, h.mdifferentiableAt⟩)
    rw [curveVelocity_eq_zero_of_not_mdifferentiableAt hd,
      deriv_zero_of_not_differentiableAt hd']
    simp only [map_zero]

namespace IsLocallyAbsolutelyContinuousCurveOn

variable [CompleteSpace E]

/-- Let `c` be a curve in the chart at `x₀` that is absolutely continuous on `[p, q]`, and suppose
that the chart metric is continuous along `c`. If `f` is continuous and `|f x| ≤ √|x|`, then `f`
of the square of the derivative of `c` for the chart metric is integrable on `[p, q]`. -/
private theorem integrableOn_comp_chartMetric_deriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {x₀ : M} {c : ℝ → E} {p q : ℝ}
    (hpq : p ≤ q) (hc : AbsolutelyContinuousOnInterval c p q)
    (hG : ContinuousOn (fun r ↦ g.chartMetric x₀ (c r)) (Icc p q)) {f : ℝ → ℝ} (hf : Continuous f)
    (hle : ∀ x, |f x| ≤ √|x|) :
    IntegrableOn (fun r ↦ f (g.chartMetric x₀ (c r) (deriv c r) (deriv c r))) (Icc p q) := by
  -- Instance search does not find the metrizability of the nested operator space by itself.
  have hmetr (G : Type _) [NormedAddCommGroup G] [NormedSpace ℝ G] :
      TopologicalSpace.PseudoMetrizableSpace (E →L[ℝ] G) := inferInstance
  have := hmetr (E →L[ℝ] ℝ)
  have hd := aestronglyMeasurable_deriv c (volume.restrict (Icc p q))
  have hmeas := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hG.aestronglyMeasurable measurableSet_Icc).prodMk hd)).prodMk hd)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (E := E →L[ℝ] E →L[ℝ] ℝ) hG
  have hint : IntegrableOn (deriv c) (Icc p q) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).1
      hc.boundedVariationOn.intervalIntegrable_deriv_of_completeSpace
  refine (hint.norm.const_mul √C).mono' (hf.comp_aestronglyMeasurable hmeas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hsq : |g.chartMetric x₀ (c r) (deriv c r) (deriv c r)| ≤ C * ‖deriv c r‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine ((g.chartMetric x₀ (c r)).le_opNorm₂ _ _).trans ?_
    rw [mul_assoc, ← sq]
    gcongr
    exact hC r hr
  calc ‖f (g.chartMetric x₀ (c r) (deriv c r) (deriv c r))‖
      ≤ √|g.chartMetric x₀ (c r) (deriv c r) (deriv c r)| := hle _
    _ ≤ √(C * ‖deriv c r‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √C * ‖deriv c r‖ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Let `γ` be a locally absolutely continuous curve on an interval and `g` a continuous
nondegenerate metric. If `f` is continuous and `|f x| ≤ √|x|`, then `f(g(γ', γ'))` is locally
integrable. The functions `√|x|`, `√x` and `√(-x)` give the integrands of length integrals. -/
theorem locallyIntegrableOn_comp_apply_curveVelocity
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {f : ℝ → ℝ} (hf : Continuous f)
    (hle : ∀ x, |f x| ≤ √|x|) :
    LocallyIntegrableOn (fun t ↦ f (g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) s := by
  intro t ht
  obtain ⟨U, hU, hac⟩ := (isLocallyAbsolutelyContinuousCurveOn_iff.1 h).2 t ht
  have hsrc : γ ⁻¹' (extChartAt I (γ t)).source ∈ 𝓝[s] t :=
    h.continuousOn t ht (extChartAt_source_mem_nhds (γ t))
  -- A compact interval in `s` around `t` on which the chart at `γ t` can be used.
  obtain ⟨O, hO, htO, hOs⟩ := mem_nhdsWithin.1 (Filter.inter_mem hU hsrc)
  obtain ⟨a, b, htab, hab, habO⟩ := exists_Icc_mem_subset_of_mem_nhds (hO.mem_nhds htO)
  obtain ⟨c, d, hcds, -, htcd, hcd⟩ := hs.exists_Icc_mem_nhdsWithin ht ht
  have hsub : Icc (a ⊔ c) (b ⊓ d) ⊆ O ∩ s := by
    rw [← Icc_inter_Icc]
    exact inter_subset_inter habO hcds
  have hpq : a ⊔ c ≤ b ⊓ d := (sup_le htab.1 htcd.1).trans (le_inf htab.2 htcd.2)
  have hsrc' : MapsTo γ (Icc (a ⊔ c) (b ⊓ d)) (extChartAt I (γ t)).source :=
    fun r hr ↦ (hOs (hsub hr)).2
  have hG : ContinuousOn (fun r ↦ g.chartMetric (γ t) ((extChartAt I (γ t) ∘ γ) r))
      (Icc (a ⊔ c) (b ⊓ d)) :=
    (g.contDiffOn_chartMetric_of_le (n := 0) zero_le (γ t)).continuousOn.comp
      ((continuousOn_extChartAt (γ t)).comp
        (h.continuousOn.mono (hsub.trans inter_subset_right)) hsrc')
      fun _ hr ↦ (extChartAt I (γ t)).map_source (hsrc' hr)
  have hint := integrableOn_comp_chartMetric_deriv g hpq
    (hac.on_uIcc ((uIcc_of_le hpq).trans_subset fun r hr ↦ (hOs (hsub hr)).1)) hG hf hle
  refine ⟨Icc (a ⊔ c) (b ⊓ d), ?_, ?_⟩
  · rw [← Icc_inter_Icc]
    exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hab) hcd
  rw [integrableOn_Icc_iff_integrableOn_Ioo] at hint ⊢
  refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  have hrs : s ∈ 𝓝 r := Filter.mem_of_superset (Icc_mem_nhds hr.1 hr.2)
    (hsub.trans inter_subset_right)
  exact congrArg f (g.apply_curveVelocity_eq_chartMetric (h.continuousOn.continuousAt hrs)
    (hsrc' (Ioo_subset_Icc_self hr))).symm

/-- Let `γ` be a locally absolutely continuous curve on `[a, b]` and `g` a continuous nondegenerate
metric. If `f` is continuous and `|f x| ≤ √|x|`, then `f(g(γ', γ'))` is interval integrable. -/
theorem intervalIntegrable_comp_apply_curveVelocity
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ (uIcc a b))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {f : ℝ → ℝ} (hf : Continuous f)
    (hle : ∀ x, |f x| ≤ √|x|) :
    IntervalIntegrable (fun t ↦ f (g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))
      volume a b :=
  ((h.locallyIntegrableOn_comp_apply_curveVelocity ordConnected_uIcc g hf
    hle).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

end IsLocallyAbsolutelyContinuousCurveOn

end TauCeti.Manifold
