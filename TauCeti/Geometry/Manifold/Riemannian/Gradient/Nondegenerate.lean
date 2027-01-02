/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient

/-!
# The sharp map and the gradient of a Riemannian metric

On a manifold with a Riemannian bundle structure on its tangent spaces, the vector dual to a
covector is given by the Riesz isomorphism `Riemannian.Tensor.rieszDual` and by the sharp map
`TauCeti.Manifold.ContMDiffNondegenerateMetric.sharp` of the underlying nondegenerate metric. The
two agree. Hence so do the two gradients of a function, `TauCeti.Manifold.mgradient` and
`TauCeti.Manifold.ContMDiffNondegenerateMetric.gradient`, which are the duals of its differential
in these two senses, and formulas for metrics of any signature specialize to formulas for
`mgradient`.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.sharp_ofRiemannianBundle`: for the metric of a
  Riemannian bundle the sharp of a covector is its Riesz dual.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.gradient_ofRiemannianBundle`: for the metric of a
  Riemannian bundle the gradient is `TauCeti.Manifold.mgradient`.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For the metric of a Riemannian bundle structure, the sharp of a covector is its Riesz dual. -/
theorem sharp_ofRiemannianBundle (x : M) (φ : TangentSpace I x →L[ℝ] ℝ) :
    (ofRiemannianBundle I M).sharp x φ = Riemannian.Tensor.rieszDual (I := I) x φ :=
  ((eq_sharp_iff _ _ _ _).2 fun w ↦ by
    rw [ofRiemannianBundle_apply, Riemannian.Tensor.inner_rieszDual,
      ContinuousLinearMap.coe_coe]).symm

/-- For the metric of a Riemannian bundle structure, the metric gradient is
`TauCeti.Manifold.mgradient`. -/
@[simp]
theorem gradient_ofRiemannianBundle (u : M → ℝ) :
    (ofRiemannianBundle I M).gradient u = mgradient I u :=
  funext fun x ↦ eq_mgradient_iff.mpr fun v ↦ by
    rw [← ofRiemannianBundle_apply I M (k := ∞), apply_gradient_left]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
