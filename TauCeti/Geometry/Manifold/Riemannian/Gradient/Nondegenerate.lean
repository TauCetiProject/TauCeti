/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient

/-!
# The Riemannian gradient as the gradient of a nondegenerate metric

On a manifold with a Riemannian bundle structure on its tangent spaces, the gradient of a function
is defined twice: `TauCeti.Manifold.mgradient` is the Riesz dual of the differential, and
`TauCeti.Manifold.ContMDiffNondegenerateMetric.gradient` is its dual for the underlying
nondegenerate metric. The two agree, so formulas for metrics of any signature specialize to
formulas for `mgradient`.

## Main results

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

/-- For the metric of a Riemannian bundle structure, the metric gradient is
`TauCeti.Manifold.mgradient`. -/
@[simp]
theorem gradient_ofRiemannianBundle [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (u : M → ℝ) :
    (ofRiemannianBundle I M).gradient u = mgradient I u :=
  funext fun x ↦ eq_mgradient_iff.mpr fun v ↦ by
    rw [← ofRiemannianBundle_apply I M (k := ∞), apply_gradient_left]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
