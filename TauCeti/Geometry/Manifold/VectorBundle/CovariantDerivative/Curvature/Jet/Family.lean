/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates

/-!
# Curvature jets of smooth metric families

Each lowered curvature coefficient in a fixed chart is jointly continuous in time
and the chart point for a smooth metric family on a manifold without boundary.
-/

public section

open Bundle Set TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.IsSmoothMetricFamilyOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In a fixed chart, each lowered curvature coefficient of a smooth metric family is
continuous jointly in time and the chart point. -/
theorem continuousAt_riemannLoweredOfJet_chartMetric
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hr : IsSmoothMetricFamilyOn r univ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℝ E) (a : M) {t : ℝ} {z : E}
    (hz : z ∈ (extChartAt I a).target) (i j k l : ι) :
    let m (s : ℝ) := (r s).toNondegenerateMetric.chartMetric a
    ContinuousAt (fun q : ℝ × E ↦ riemannLoweredOfJet
      (LinearMap.toMatrix₂ b b (m q.1 q.2).toBilinForm)
      (fun k i j ↦ fderiv ℝ (fun x ↦ m q.1 x (b i) (b j)) q.2 (b k))
      (fun l k i j ↦ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ m q.1 y (b i) (b j)) x (b k))
        q.2 (b l)) i j k l) (t, z) := by
  classical
  dsimp only
  obtain ⟨h₀, h₁, h₂⟩ := hr.continuousAt_chartMetric_jets b a (t := t) hz
  exact h₀.riemannLoweredOfJet
    ((r t).toNondegenerateMetric.det_toMatrix₂_chartMetric_ne_zero b hz) h₁ h₂ i j k l

end TauCeti.IsSmoothMetricFamilyOn
