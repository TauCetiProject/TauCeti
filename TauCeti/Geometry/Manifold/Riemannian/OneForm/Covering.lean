/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Covering
public import TauCeti.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Pullback

/-!
# Metric-dual flows on Riemannian coverings

Pullback along a Riemannian covering preserves the maximal metric-dual trajectory interval
through each point, including on manifolds with boundary. Finite dimensionality of the base
model transfers upstairs by injectivity of the differential. When the base is Hausdorff and the
scaled metric dual is `C¹` at image points, the flows agree after projection at all times,
fixing initial points off the domain. A `C¹` form and metric on a `C²` base suffice by
`IsSmoothForm.contMDiff_metricDual`. Constant rescalings include both directions of the flow.
The descending comparison lets one study trajectories on a period cover using a primitive
of the pulled-back form.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.IsLocalRiemannianIsometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {p : M → N}

/-- A Riemannian covering preserves the maximal time interval of a metric-dual trajectory.
The scalar `c` gives both signs of the flow and the stationary flow at `c = 0`. -/
theorem maximalIntegralCurveInterval_smul_metricDual_mpullback
    (hp : IsLocalRiemannianIsometry I J p) (hcov : IsCoveringMap p)
    (α : RoughForm J N ℝ 1) (c : ℝ) (x : M) :
    let _ : FiniteDimensional ℝ E :=
      finiteDimensional_of_injective_mfderiv (hp.mfderiv_injective x)
    maximalIntegralCurveInterval (c • (mpullback I J p α).metricDual) x =
      maximalIntegralCurveInterval (c • α.metricDual) (p x) := by
  intro hE
  exact hcov.maximalIntegralCurveInterval_eq
    (fun y ↦ (IsDiffImmersionAt.of_mfderiv_isInvertible
      (hp.isInvertible_mfderiv y)).isEmbedding_mfderiv)
    (fun y ↦ by simp only [Pi.smul_apply, map_smul, hp.mfderiv_metricDual_mpullback]) x

/-- The flow of the scaled metric dual upstairs projects to the corresponding base flow
at every time. Outside the common interval both flows fix their initial points. -/
theorem apply_flowOf_smul_metricDual_mpullback [T2Space N]
    (hp : IsLocalRiemannianIsometry I J p) (hcov : IsCoveringMap p)
    (α : RoughForm J N ℝ 1) (c : ℝ)
    (hα : ∀ z, CMDiffAt 1 (fun y ↦ (⟨y, (c • α.metricDual) y⟩ : TangentBundle J N)) (p z))
    (t : ℝ) (x : M) :
    let _ : FiniteDimensional ℝ E :=
      finiteDimensional_of_injective_mfderiv (hp.mfderiv_injective x)
    p (flowOf (c • (mpullback I J p α).metricDual) t x) =
      flowOf (c • α.metricDual) t (p x) := by
  intro hE
  exact hcov.apply_flowOf
    (fun y ↦ (IsDiffImmersionAt.of_mfderiv_isInvertible
      (hp.isInvertible_mfderiv y)).isEmbedding_mfderiv)
    (fun y ↦ by simp only [Pi.smul_apply, map_smul, hp.mfderiv_metricDual_mpullback])
    hα t x

end TauCeti.IsLocalRiemannianIsometry
