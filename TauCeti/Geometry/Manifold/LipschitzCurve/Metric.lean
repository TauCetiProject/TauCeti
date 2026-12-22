/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LipschitzCurve
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Calculus.Rademacher

/-!
# The square of the velocity of a locally Lipschitz curve is integrable

Let `g` be a continuous nondegenerate metric of any signature on a manifold and let `γ` be a locally
Lipschitz curve on an interval `s`. The function `t ↦ g(γ'(t), γ'(t))`, with the junk value `0`
where `γ` is not differentiable, is locally integrable on `s`: in a chart it is the chart metric,
which is continuous along the curve, evaluated on the derivative of a Lipschitz function, which is
measurable and bounded. In particular it is integrable over compact intervals, so that energy and
length integrals of such curves are finite.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_curveVelocity_eq_chartMetric`: the square of
  the velocity in a chart.
* `TauCeti.Manifold.IsLocallyLipschitzCurveOn.locallyIntegrableOn_apply_curveVelocity` and
  `TauCeti.Manifold.IsLocallyLipschitzCurveOn.intervalIntegrable_apply_curveVelocity`:
  integrability.
-/

public section

open MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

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
      rfl
    rw [g.apply_eq_chartMetric_continuousLinearMapAt hsrc, hv]
  · have hv : curveVelocity I γ t = 0 := by
      rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hd]
      rfl
    have hd' : ¬DifferentiableAt ℝ (extChartAt I x₀ ∘ γ) t := fun h ↦
      hd ((mdifferentiableAt_iff_target_of_mem_source hsrc').2 ⟨hc, h.mdifferentiableAt⟩)
    rw [hv, deriv_zero_of_not_differentiableAt hd']
    simp only [map_zero]

namespace IsLocallyLipschitzCurveOn

variable [CompleteSpace E]

/-- Let `c` be a curve in the chart at `x₀` that is `K`-Lipschitz on an open set `V` of finite
measure, and suppose that the chart metric is continuous and bounded along `c`. Then the square of
the derivative of `c` for the chart metric is integrable on `V`. -/
private theorem integrableOn_chartMetric_deriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {x₀ : M} {c : ℝ → E} {V : Set ℝ}
    (hV : IsOpen V) (hfin : volume V < ⊤) (hG : ContinuousOn (fun r ↦ g.chartMetric x₀ (c r)) V)
    {C : ℝ} (hC : ∀ r ∈ V, ‖g.chartMetric x₀ (c r)‖ ≤ C) {K : ℝ≥0} (hK : LipschitzOnWith K c V) :
    IntegrableOn (fun r ↦ g.chartMetric x₀ (c r) (deriv c r) (deriv c r)) V := by
  -- Instance search does not find the metrizability of the nested operator space by itself.
  have hmetr (G : Type _) [NormedAddCommGroup G] [NormedSpace ℝ G] :
      TopologicalSpace.PseudoMetrizableSpace (E →L[ℝ] G) := inferInstance
  have := hmetr (E →L[ℝ] ℝ)
  have hd := aestronglyMeasurable_deriv c (volume.restrict V)
  have hmeas := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hG.aestronglyMeasurable hV.measurableSet).prodMk hd)).prodMk hd)
  refine .of_bound hfin hmeas (C * K * K) ?_
  filter_upwards [ae_restrict_mem hV.measurableSet] with r hr
  have hdr : ‖deriv c r‖ ≤ K := norm_deriv_le_of_lipschitzOn (hV.mem_nhds hr) hK
  refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
  have hC₀ : 0 ≤ C := (norm_nonneg (E := E →L[ℝ] E →L[ℝ] ℝ) _).trans (hC r hr)
  gcongr
  exact hC r hr

/-- The square of the velocity of a locally Lipschitz curve on an interval is locally integrable,
for a continuous nondegenerate metric. -/
theorem locallyIntegrableOn_apply_curveVelocity (h : IsLocallyLipschitzCurveOn I γ s)
    (hs : s.OrdConnected) (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) :
    LocallyIntegrableOn (fun t ↦ g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) s := by
  intro t ht
  obtain ⟨U, hU, K, -, hK⟩ := isLocallyLipschitzCurveOn_iff.1 h t ht
  have hmem : ∀ᶠ r in 𝓝[s] t, γ r ∈ (extChartAt I (γ t)).source :=
    (h.continuousOn t ht) (extChartAt_source_mem_nhds (γ t))
  have hcomp : ContinuousOn (fun r ↦ g.chartMetric (γ t) ((extChartAt I (γ t) ∘ γ) r))
      (s ∩ γ ⁻¹' (extChartAt I (γ t)).source) :=
    (g.contDiffOn_chartMetric_of_le (n := 0) zero_le (γ t)).continuousOn.comp
      ((continuousOn_extChartAt (γ t)).comp (h.continuousOn.mono inter_subset_left)
        fun _ hr ↦ hr.2) fun _ hr ↦ (extChartAt I (γ t)).map_source hr.2
  have hbdd := (ContinuousWithinAt.norm (E := E →L[ℝ] E →L[ℝ] ℝ)
    ((hcomp t ⟨ht, mem_extChartAt_source (γ t)⟩).mono_of_mem_nhdsWithin
      (Filter.inter_mem self_mem_nhdsWithin hmem))).eventually_lt_const (lt_add_one _)
  obtain ⟨O, hO, htO, hOs⟩ := mem_nhdsWithin.1
    (Filter.inter_mem (Filter.inter_mem hU hmem) hbdd)
  -- On the open set `V`, almost all of a neighbourhood of `t` in `s`, the function is given by the
  -- chart metric.
  set V : Set ℝ := O ∩ Metric.ball t 1 ∩ interior s
  have hVo : IsOpen V := (hO.inter Metric.isOpen_ball).inter isOpen_interior
  have hVs : V ⊆ O ∩ s := fun r hr ↦ ⟨hr.1.1, interior_subset hr.2⟩
  have hVsrc : ∀ r ∈ V, γ r ∈ (extChartAt I (γ t)).source := fun r hr ↦ (hOs (hVs hr)).1.2
  have hint := integrableOn_chartMetric_deriv g hVo
    ((measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt measure_ball_lt_top)
    (hcomp.mono fun r hr ↦ ⟨(hVs hr).2, hVsrc r hr⟩) (fun r hr ↦ (hOs (hVs hr)).2.le)
    (hK.mono fun r hr ↦ (hOs (hVs hr)).1.1)
  refine ⟨O ∩ Metric.ball t 1 ∩ s, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
    ((hO.inter Metric.isOpen_ball).mem_nhds ⟨htO, Metric.mem_ball_self one_pos⟩))
    self_mem_nhdsWithin, ?_⟩
  have hae : (O ∩ Metric.ball t 1 ∩ s : Set ℝ) =ᵐ[volume] V := by
    refine Filter.EventuallyEqSet.inter .rfl ?_
    filter_upwards [hs.convex.ae_mem_interior] with r hr using ⟨hr, fun hr' ↦ interior_subset hr'⟩
  refine (integrableOn_congr_set_ae hae).2 (hint.congr_fun (fun r hr ↦ ?_) hVo.measurableSet)
  exact (g.apply_curveVelocity_eq_chartMetric
    (h.continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 hr.2)) (hVsrc r hr)).symm

/-- The square of the velocity of a locally Lipschitz curve on `[a, b]` is interval integrable, for
a continuous nondegenerate metric. -/
theorem intervalIntegrable_apply_curveVelocity (h : IsLocallyLipschitzCurveOn I γ (uIcc a b))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) :
    IntervalIntegrable (fun t ↦ g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))
      volume a b :=
  ((h.locallyIntegrableOn_apply_curveVelocity ordConnected_uIcc g).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

end IsLocallyLipschitzCurveOn

end TauCeti.Manifold
