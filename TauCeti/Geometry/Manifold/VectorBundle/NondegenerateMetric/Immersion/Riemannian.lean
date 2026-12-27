/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Norm
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.SecondFundamentalForm
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Immersions into Riemannian manifolds as nondegenerate immersions

Let `f : M → N` be a map into a manifold whose tangent spaces carry the inner products of a
Riemannian bundle, and let `g` be a nondegenerate metric on `N` whose value is that inner product.
Then the induced form is strong wherever the differential of `f` is injective and `M` is modelled on
a finite-dimensional space, and the splitting and the second fundamental form of the nondegenerate
theory are those of the Riemannian theory. The Riemannian shape operator takes values in
`range df_x`, and the one here in `T_x M`; they correspond under `df_x`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`, for `g y v w = ⟪v, w⟫`:

* `isInvertible_inducedFormL_of_apply_eq_inner`: the induced form of an immersion is strong.
* `normalSpace_eq_orthogonalNormalSpace`, `normalPart_eq_starProjection`,
  `mfderiv_tangentialPart_eq_starProjection`: the two splittings agree.
* `normalConnection_eq_immersionNormalConnection`,
  `mfderiv_shapeOperator_eq_immersionShapeOperator`,
  `secondFundamentalForm_eq_immersionSecondFundamentalFormAt`: so do the normal connections, the
  shape operators and the second fundamental forms.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 8.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4.
-/

public section

open Bundle CovariantDerivative
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := J) (M := N) k} {f : M → N} {x : M}

/-- The form induced from a Riemannian metric is strong at a point where the differential is
injective, if the source has a finite-dimensional model space. -/
theorem isInvertible_inducedFormL_of_apply_eq_inner [FiniteDimensional ℝ E]
    (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w)
    (hinj : Function.Injective (mfderiv I J f x)) : (g.inducedFormL I f x).IsInvertible := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  refine ContinuousLinearMap.isInvertible_of_injective
    ((injective_iff_map_eq_zero _).2 fun v hv ↦ hinj ?_)
  have h : g.inducedFormL I f x v v = 0 := by rw [hv, zero_apply]
  rw [inducedFormL_apply, hg, inner_self_eq_zero] at h
  rw [h, map_zero]

/-- For a Riemannian metric, the normal space is the orthogonal complement of the range of the
differential. -/
theorem normalSpace_eq_orthogonalNormalSpace
    (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w) :
    g.normalSpace I f x = orthogonalNormalSpace I J f x := by
  ext w
  simp only [mem_normalSpace_iff, mem_orthogonalNormalSpace_iff, hg, real_inner_comm]

section Projection

variable [FiniteDimensional ℝ F]

/-- For a Riemannian metric, the image of the tangential part is the orthogonal projection to the
range of the differential. -/
theorem mfderiv_tangentialPart_eq_starProjection
    (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w)
    (hx : (g.inducedFormL I f x).IsInvertible) (w : TangentSpace J (f x)) :
    mfderiv I J f x (g.tangentialPart I f x w) =
      (LinearMap.range (mfderiv I J f x).toLinearMap).starProjection w := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _)
    ?_).symm
  rintro _ ⟨v, rfl⟩
  have h := mem_normalSpace_iff.1 (normalPart_mem hx w) v
  rwa [normalPart_apply, hg] at h

/-- For a Riemannian metric, the normal part is the orthogonal projection to the normal space. -/
theorem normalPart_eq_starProjection
    (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w)
    (hx : (g.inducedFormL I f x).IsInvertible) (w : TangentSpace J (f x)) :
    g.normalPart I f x w = (orthogonalNormalSpace I J f x).starProjection w := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (normalSpace_eq_orthogonalNormalSpace (I := I) hg ▸ normalPart_mem hx w) fun n hn ↦ ?_).symm
  rw [← normalSpace_eq_orthogonalNormalSpace (I := I) hg] at hn
  rw [inner_sub_left, ← hg, ← hg, apply_normalPart_of_mem hn, sub_self]

variable {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}

/-- For a Riemannian metric, the normal connection is `TauCeti.immersionNormalConnection`. -/
theorem normalConnection_eq_immersionNormalConnection [IsManifold J 2 N]
    (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w)
    (hx : (g.inducedFormL I f x).IsInvertible) (ν : Π y : M, TangentSpace J (f y))
    (X : Π y : M, TangentSpace I y) :
    g.normalConnection I cov f ν x (X x) = immersionNormalConnection cov f ν X x := by
  rw [normalConnection_apply, normalPart_eq_starProjection hg hx, immersionNormalConnection_def]

/-- For a Riemannian metric, the image of the shape operator under the differential is
`TauCeti.immersionShapeOperator`. -/
theorem mfderiv_shapeOperator_eq_immersionShapeOperator [IsManifold J 2 N]
    (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w)
    (hx : (g.inducedFormL I f x).IsInvertible) (ν : Π y : M, TangentSpace J (f y))
    (X : Π y : M, TangentSpace I y) :
    mfderiv I J f x (g.shapeOperator I cov f ν x (X x)) = immersionShapeOperator cov f ν X x := by
  rw [shapeOperator_apply, map_neg, mfderiv_tangentialPart_eq_starProjection hg hx,
    immersionShapeOperator_def]

/-- **Agreement with the Riemannian theory.** For a Riemannian metric, the second fundamental form
is `TauCeti.immersionSecondFundamentalFormAt`. -/
theorem secondFundamentalForm_eq_immersionSecondFundamentalFormAt [FiniteDimensional ℝ E]
    [IsManifold I 2 M] [IsManifold J 2 N]
    (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w)
    (hx : (g.inducedFormL I f x).IsInvertible) :
    g.secondFundamentalForm I cov f x = immersionSecondFundamentalFormAt cov f x := by
  by_cases hf : ContMDiffAt I J 2 f x
  · ext v w
    have hV := FiberBundle.mdifferentiableAt_extend I E v
    have hW := FiberBundle.mdifferentiableAt_extend I E w
    have h1 := secondFundamentalForm_apply (cov := cov) hf hx hW v
    have h2 := immersionSecondFundamentalFormAt_apply (cov := cov) hf hV hW
    rw [immersionSecondFundamentalForm_def, FiberBundle.extend_apply_self,
      FiberBundle.extend_apply_self] at h2
    rw [FiberBundle.extend_apply_self, normalPart_eq_starProjection hg hx] at h1
    exact h1.trans h2.symm
  · rw [secondFundamentalForm_of_not_contMDiffAt hf,
      immersionSecondFundamentalFormAt_of_not_contMDiffAt hf]

end Projection

end TauCeti.Manifold.ContMDiffNondegenerateMetric
