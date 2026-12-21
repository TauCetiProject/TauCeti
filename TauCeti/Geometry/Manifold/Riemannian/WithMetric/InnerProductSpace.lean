/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# The standard metric copy of an inner product space

The standard metric copy is Riemannian isometric to the underlying inner product space.
-/

public noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.WithMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The metric copy of a Euclidean space with its standard metric is isometric to that space. -/
def riemannianIsometryVectorSpace {n : ℕ∞ω} (hn : n ≤ ω) :
    RiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E)
      (WithMetric ((riemannianMetricVectorSpace E).ofLE hn)) E :=
  riemannianIsometryOfInner _ fun x v w ↦ by
    rw [ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]

/-- The Euclidean metric-copy isometry evaluates to its underlying point. -/
@[simp]
theorem riemannianIsometryVectorSpace_apply {n : ℕ∞ω} (hn : n ≤ ω)
    (x : WithMetric ((riemannianMetricVectorSpace E).ofLE hn)) :
    riemannianIsometryVectorSpace hn x = x.ofWithMetric :=
  riemannianIsometryOfInner_apply _ _ _

/-- The standard metric copy of a Euclidean space has its usual extended distance. -/
@[simp]
theorem riemannianEDist_vectorSpace_eq_edist {n : ℕ∞ω} (hn : n ≤ ω) (a b : E) :
    riemannianEDist 𝓘(ℝ, E)
      (toWithMetric ((riemannianMetricVectorSpace E).ofLE hn) a)
      (toWithMetric ((riemannianMetricVectorSpace E).ofLE hn) b) = edist a b := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  simpa only [riemannianIsometryVectorSpace_apply, ofWithMetric_toWithMetric] using
    ((riemannianIsometryVectorSpace hn).riemannianEDist_eq
      (toWithMetric ((riemannianMetricVectorSpace E).ofLE hn) a)
      (toWithMetric ((riemannianMetricVectorSpace E).ofLE hn) b)).symm

end TauCeti.WithMetric
