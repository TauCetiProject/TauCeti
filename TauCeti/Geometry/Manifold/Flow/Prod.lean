/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Prod

/-!
# The flow of a product vector field

For vector fields `X` on `M` and `Y` on `N`, the trajectories of the product field
`TauCeti.Manifold.prodVectorField X Y` on `M × N` are the pairs of trajectories of the factors, run
with the same time (`TauCeti.Manifold.maximalIntegralCurveInterval_prodVectorField` and
`TauCeti.Manifold.maximalIntegralCurve_prodVectorField`). So a product of complete fields is
complete, and conversely when neither factor is empty. For complete `C¹` fields the global flow of
the product field is the product `Flow.prod` of the global flows.

## Main results

* `TauCeti.IsCompleteVectorField.prodVectorField`,
  `TauCeti.Manifold.isCompleteVectorField_prodVectorField_iff`: completeness of a product field.
* `TauCeti.Manifold.globalFlow_prodVectorField`: the global flow of a product of complete `C¹`
  fields.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  {X : (x : M) → TangentSpace I x} {Y : (y : N) → TangentSpace J y}

/-- **A product of complete vector fields is complete.** -/
theorem IsCompleteVectorField.prodVectorField (hX : IsCompleteVectorField X)
    (hY : IsCompleteVectorField Y) : IsCompleteVectorField (Manifold.prodVectorField X Y) :=
  isCompleteVectorField_iff_maximalIntegralCurveInterval.2 fun p ↦ by
    rw [Manifold.maximalIntegralCurveInterval_prodVectorField p.1 p.2,
      hX.maximalIntegralCurveInterval_eq_univ, hY.maximalIntegralCurveInterval_eq_univ, inter_univ]

namespace Manifold

/-- On a product of nonempty manifolds, a product field is complete exactly when both factors
are. -/
@[simp]
theorem isCompleteVectorField_prodVectorField_iff [Nonempty M] [Nonempty N] :
    IsCompleteVectorField (prodVectorField X Y) ↔
      IsCompleteVectorField X ∧ IsCompleteVectorField Y := by
  simp only [isCompleteVectorField_iff_maximalIntegralCurveInterval, Prod.forall, ← top_eq_univ,
    maximalIntegralCurveInterval_prodVectorField, inf_eq_top_iff, forall_and, forall_const]

end Manifold

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  [T2Space N] [IsManifold J 1 N] [BoundarylessManifold J N]

/-- The global flow of a product of complete `C¹` fields is the product of the global flows. -/
theorem Manifold.globalFlow_prodVectorField [CompleteSpace E] [CompleteSpace F]
    (hX : ContMDiff I I.tangent 1 (T% X)) (hXc : IsCompleteVectorField X)
    (hY : ContMDiff J J.tangent 1 (T% Y)) (hYc : IsCompleteVectorField Y) :
    globalFlow (prodVectorField X Y) (contMDiff_prodVectorField hX hY) (hXc.prodVectorField hYc) =
      (globalFlow X hX hXc).prod (globalFlow Y hY hYc) := by
  refine Flow.ext fun t p ↦ ?_
  simpa only [Flow.prod_apply, globalFlow_apply] using
    maximalIntegralCurve_prodVectorField hX hY
      (mem_flowDomain.1 ((hXc.prodVectorField hYc).mem_flowDomain t p))

end TauCeti
