/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OrientedJacobian
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

/-!
# The restricted metric and orientation of an open submanifold

Let `U` be an open subset of an oriented Riemannian manifold `M`, with the restricted metric
(`TauCeti.Manifold.instRiemannianBundleOpen`) and the restricted orientation
(`TauCeti.Manifold.Orientation.restrict`). At `x ∈ U` the identification
`TauCeti.Manifold.tangentSpaceOpenLinearIsometryEquiv` of the tangent spaces of `U` and `M` is an
isometry that preserves orientation, so its oriented Jacobian is one.

## Main results

* `TauCeti.Manifold.Orientation.orientedJacobian_tangentSpaceOpenLinearIsometryEquiv`: the
  identification of the tangent spaces of `U` and `M` has oriented Jacobian one.
-/

public section

open Bundle TopologicalSpace
open scoped Manifold TauCeti

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {n : ℕ} {oM : Manifold.Orientation I M (Fin n)}

/-- The identification of the tangent spaces of `U` and of `M` at `x ∈ U` is an isometry for the
restricted metric which carries the restricted orientation to that of `M`, so its Jacobian is
one. -/
theorem orientedJacobian_tangentSpaceOpenLinearIsometryEquiv {U : Opens M} (x : U) :
    letI := (oM.restrict U).fact_finrank_tangentSpace x
    letI := oM.fact_finrank_tangentSpace x
    ((oM.restrict U).orientationAt x).orientedJacobian (oM.orientationAt x)
      (Manifold.tangentSpaceOpenLinearIsometryEquiv (I := I) U x).toLinearMap = 1 := by
  let := (oM.restrict U).fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace x
  refine _root_.Orientation.orientedJacobian_linearIsometryEquiv_of_map_eq _ _ _ ?_
  rw [Manifold.toLinearEquiv_tangentSpaceOpenLinearIsometryEquiv]
  exact map_orientationAt_restrict oM U x

end TauCeti.Manifold.Orientation
