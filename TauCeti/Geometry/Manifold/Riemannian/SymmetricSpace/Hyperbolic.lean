/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Lorentz
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.Basic

/-!
# Hyperbolic space as a Riemannian symmetric space

Hyperbolic space is a finite-dimensional real inner product space `E` with the metric
`TauCeti.Manifold.hyperboloidGraphMetric` induced from the Lorentz form of `ℝ × E` by the graph
parametrization of the hyperboloid. For a point `p` of the hyperboloid, the Lorentz transformation
`v ↦ -v - 2 ⟨p, v⟩ p` fixes `p` and is `-1` on the tangent hyperplane at `p`, so it induces a
symmetry at `p`. Hence hyperbolic space is a Riemannian symmetric space.

## Main results

* `TauCeti.isSymmetryAt_hyperboloidGraphIsometry_pointReflection`: the reflection of the hyperboloid
  in `p` is a symmetry at `p`.
* `TauCeti.isRiemannianSymmetricSpace_hyperboloidGraphMetric`: hyperbolic space is a Riemannian
  symmetric space.

## References

* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, third edition, Sections 3.1–3.2
  (the hyperboloid model).
* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*.
-/

public section

open TauCeti.Manifold
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The point reflection of the hyperboloid in `p` is a symmetry of hyperbolic space at `p`.** -/
theorem isSymmetryAt_hyperboloidGraphIsometry_pointReflection
    (p : WithMetric (hyperboloidGraphMetric E)) :
    RiemannianIsometry.IsSymmetryAt (I := 𝓘(ℝ, E))
      (hyperboloidGraphIsometry
        (Hyperboloid.minkowskiNormSq_pointReflection (Hyperboloid.parametrization p.ofWithMetric))
        (Hyperboloid.mapsTo_futureCone_pointReflection _)) p where
  involutive x := by
    apply WithMetric.ofWithMetric_injective
    apply Hyperboloid.parametrization.injective
    apply Subtype.ext
    rw [coe_parametrization_hyperboloidGraphIsometry, coe_parametrization_hyperboloidGraphIsometry,
      Hyperboloid.involutive_pointReflection]
  apply_self := by
    apply WithMetric.ofWithMetric_injective
    rw [ofWithMetric_hyperboloidGraphIsometry, Hyperboloid.pointReflection_self,
      Hyperboloid.coe_parametrization]
  mfderiv_apply v := by
    have h (w : E) : (Hyperboloid.pointReflection (Hyperboloid.parametrization p.ofWithMetric)
        (Hyperboloid.tangentLift (Hyperboloid.parametrization p.ofWithMetric) w)).2 = -w := by
      rw [Hyperboloid.pointReflection_of_mem_tangent _ (Hyperboloid.tangentLift_mem _ _),
        Prod.snd_neg, Hyperboloid.tangentLift_apply]
    exact (mfderiv_hyperboloidGraphIsometry_apply _ _ p v).trans (h v)

/-- **Hyperbolic space is a Riemannian symmetric space.** -/
instance isRiemannianSymmetricSpace_hyperboloidGraphMetric :
    IsRiemannianSymmetricSpace 𝓘(ℝ, E) (WithMetric (hyperboloidGraphMetric E)) where
  exists_isSymmetryAt p := ⟨_, isSymmetryAt_hyperboloidGraphIsometry_pointReflection p⟩

end TauCeti
