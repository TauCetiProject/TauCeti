/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.MovingMetric
public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# The moving-metric action in a chart

On an ordered interval in the chart source, the quadratic coordinate action agrees with the
intrinsic moving-metric action when the coordinate velocity lifts to the curve velocity almost
everywhere. The integral-path identification follows by establishing this lift for the
interval-integrable coordinate velocity.
-/

public section
noncomputable section

open Bundle Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

namespace Manifold

/-- The quadratic chart density agrees almost everywhere with the intrinsic density of a
moving metric and potential when the coordinate velocity lifts to the curve velocity. -/
theorem ae_chartMetricDensity_eq_movingMetricDensity_of_ae_lift
    {n : ℕ∞ω} {g : ℝ → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (x₀ : M) (U : ℝ → M → ℝ)
    (hsrc : MapsTo γ (Icc a b) (extChartAt I x₀).source)
    (w : ℝ → E) (hw : ∀ᵐ s ∂volume.restrict (Icc a b),
      (trivializationAt E (TangentSpace I) x₀).symm (γ s) (w s) = curveVelocity I γ s) :
    (fun s ↦ (g s).toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ (γ s)) (w s) (w s) / 2 +
      U s ((extChartAt I x₀).symm (extChartAt I x₀ (γ s)))) =ᵐ[volume.restrict (uIoc a b)]
    (fun s ↦ (g s).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s) / 2 + U s (γ s)) := by
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hw] with s hs hws
  have hs' := hsrc (Ioc_subset_Icc_self hs)
  simp only [ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply
      (g s).toNondegenerateMetric hs',
    ContMDiffRiemannianMetric.toNondegenerateMetric_apply, (extChartAt I x₀).left_inv hs', hws]

/-- A coordinate velocity that lifts to the curve velocity almost everywhere gives the native
moving-metric action on an ordered interval contained in the chart source. -/
theorem quadraticAction_chartMetric_eq_movingMetricAction_of_ae_lift
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (x₀ : M) (U : ℝ → M → ℝ)
    (hsrc : MapsTo γ (Icc a b) (extChartAt I x₀).source)
    (w : ℝ → E) (hw : ∀ᵐ s ∂volume.restrict (Icc a b),
      (trivializationAt E (TangentSpace I) x₀).symm (γ s) (w s) = curveVelocity I γ s) :
    quadraticAction
      (fun z : ℝ × E ↦ (g z.1).toNondegenerateMetric.chartMetric x₀ z.2)
      (fun z : ℝ × E ↦ U z.1 ((extChartAt I x₀).symm z.2))
      (extChartAt I x₀ ∘ γ) w a b =
      movingMetricAction I g U γ a b := by
  rw [quadraticAction_def, movingMetricAction_def]
  exact intervalIntegral.integral_congr_ae_restrict
    (ae_chartMetricDensity_eq_movingMetricDensity_of_ae_lift hab x₀ U hsrc w hw)

variable [I.Boundaryless] [CompleteSpace E]

/-- The quadratic coordinate action of an integral path with interval-integrable coordinate
velocity equals its native moving-metric action. -/
theorem quadraticAction_chartMetric_eq_movingMetricAction
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (x₀ : M) (U : ℝ → M → ℝ)
    (hsrc : MapsTo γ (Icc a b) (extChartAt I x₀).source)
    (w : ℝ → E) (hw : IntervalIntegrable w volume a b)
    (hprimitive : ∀ s ∈ Icc a b, extChartAt I x₀ (γ s) =
      extChartAt I x₀ (γ a) + ∫ r in a..s, w r) :
    quadraticAction
      (fun z : ℝ × E ↦ (g z.1).toNondegenerateMetric.chartMetric x₀ z.2)
      (fun z : ℝ × E ↦ U z.1 ((extChartAt I x₀).symm z.2))
      (extChartAt I x₀ ∘ γ) w a b =
      movingMetricAction I g U γ a b := by
  let e := extChartAt I x₀
  let u := e ∘ γ
  have hdu := intervalIntegral.ae_hasDerivAt_of_forall_eq_add_integral hab u hw hprimitive
  have hmem : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  apply quadraticAction_chartMetric_eq_movingMetricAction_of_ae_lift hab x₀ U hsrc w
  filter_upwards [hdu, hmem] with s hs hsI
  have hs' : γ s ∈ e.source := hsrc (Ioo_subset_Icc_self hsI)
  have htarget : u s ∈ e.target := e.map_source hs'
  have heq : γ =ᶠ[𝓝 s] e.symm ∘ u := by
    filter_upwards [Ioo_mem_nhds hsI.1 hsI.2] with r hr
    exact (e.left_inv (hsrc (Ioo_subset_Icc_self hr))).symm
  have hvel := hs.curveVelocity_extChartAt_symm_comp htarget (by simp [I.range_eq_univ])
  rw [← heq.curveVelocity_eq] at hvel
  have heval : e.symm (u s) = γ s := e.left_inv hs'
  rw [heval] at hvel
  exact hvel.symm

end Manifold

end TauCeti
