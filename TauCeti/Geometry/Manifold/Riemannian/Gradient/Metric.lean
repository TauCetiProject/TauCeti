/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Gradients for a given Riemannian metric

For a `C^n` Riemannian metric `g` on the tangent bundle of `M`, given as a
`Bundle.ContMDiffRiemannianMetric`, this file recognises the negative gradient of a function
`f : M → ℝ` for the inner product installed from `g` by its inner products.

## Main results

* `Bundle.ContMDiffRiemannianMetric.inner_neg_mgradient_apply`: the negative gradient `v` of `f`
  satisfies `g (v, ·) = -df`.
* `Bundle.ContMDiffRiemannianMetric.neg_mgradient_eq_of_inner_eq_neg_mvfderiv`: if
  `g (v, ·) = -df_y`, then `v = -grad_g f y`.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- For a Riemannian metric `g` and a tangent vector `v` at `y` with `g (v, ·) = -df_y`, the vector
`v` is the negative gradient of `f` at `y`. -/
theorem neg_mgradient_eq_of_inner_eq_neg_mvfderiv
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ} {y : M}
    {v : TangentSpace I y} (hg : ∀ w, g.inner y v w = -mvfderiv I f y w) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    (-TauCeti.Manifold.mgradient I f y) = v := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [neg_eq_iff_eq_neg]
  refine ((TauCeti.Manifold.eq_mgradient_iff (I := I) (f := f) (x := y)).2 fun w ↦ ?_).symm
  rw [inner_neg_left, g.inner_eq y v w, hg, neg_neg]

/-- For a Riemannian metric `g`, the negative gradient `v` of `f` at `y` satisfies
`g (v, ·) = -df_y`. -/
theorem inner_neg_mgradient_apply
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (y : M)
    (w : TangentSpace I y) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    g.inner y (-TauCeti.Manifold.mgradient I f y) w = -mvfderiv I f y w := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [← g.inner_eq, inner_neg_left, TauCeti.Manifold.inner_mgradient]

end Bundle.ContMDiffRiemannianMetric
