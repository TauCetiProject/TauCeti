/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic

/-!
# Parallelism of the metric for the induced bilinear connection

A metric-compatible connection annihilates the metric as a section of covariant bilinear forms.
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- The topology on the tangent dual makes addition continuous. -/
local instance (y : M) : ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := inferInstance

/-- The canonical topology on continuous bilinear forms on a tangent fibre. -/
local instance (y : M) :
    TopologicalSpace (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := inferInstance

/-- The metric is parallel for the induced connection on covariant bilinear forms. -/
theorem IsMetricCompatible.bilinear_metric_eq_zero (h : g.IsMetricCompatible cov) :
    cov.bilinear (fun y ↦ g y) = 0 := by
  funext y
  ext a u v
  rw [cov.bilinear_apply (g.contMDiff.mdifferentiableAt (by simp)),
    (isMetricCompatible_iff_derivBilinearTensor_eq_zero (by simp)).mp h y]
  -- Both sides evaluate the nested zero maps, with the derivative slot in different positions.
  rfl

end TauCeti.Manifold.ContMDiffNondegenerateMetric
