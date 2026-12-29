/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The standard metric of an inner product space

The tangent spaces of a real inner product space `E`, viewed as a manifold modelled on itself, are
copies of `E`. Mathlib gives them the inner product of `E`, which is an analytic Riemannian metric
(`IsContMDiffRiemannianBundle.vectorSpace`), in particular a continuous one
(`TauCeti.instIsContinuousRiemannianBundleInnerProductSpace`).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

/-- The standard metric of a real inner product space is a continuous Riemannian metric. -/
instance instIsContinuousRiemannianBundleInnerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ω)

end TauCeti
