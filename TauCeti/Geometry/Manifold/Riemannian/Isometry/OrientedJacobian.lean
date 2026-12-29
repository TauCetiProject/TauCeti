/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OrientedJacobian
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving

/-!
# The Jacobian of an orientation-preserving local isometry

The differential of a local Riemannian isometry is an isometric isomorphism, so its oriented
Jacobian is `1` where orientations are preserved
(`TauCeti.IsLocalRiemannianIsometry.orientedJacobian_mfderiv_eq_one`).
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti.IsLocalRiemannianIsometry

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} {oM : Manifold.Orientation I M (Fin n)} {oN : Manifold.Orientation J N (Fin n)}
  {f : M → N} {x : M}

/-- The differential of a local Riemannian isometry has oriented Jacobian one at every point where
orientations are preserved. -/
theorem orientedJacobian_mfderiv_eq_one (hf : IsLocalRiemannianIsometry I J f)
    (hx : oM.IsOrientationPreservingAt oN f x) :
    letI := oM.fact_finrank_tangentSpace x
    letI := oN.fact_finrank_tangentSpace (f x)
    (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x))
      (mfderiv I J f x).toLinearMap = 1 := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  have he' : (mfderiv I J f x).toLinearMap = e.toLinearIsometry.toLinearMap :=
    LinearMap.ext fun v ↦ (he v).symm
  have hpos := Manifold.Orientation.isOrientationPreservingAt_iff_orientedJacobian_pos.1 hx
  rw [he'] at hpos ⊢
  exact (abs_of_pos hpos).symm.trans
    (_root_.Orientation.abs_orientedJacobian_linearIsometry _ _ e.toLinearIsometry)

end TauCeti.IsLocalRiemannianIsometry
