/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Norm
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.SecondFundamentalForm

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

* `exists_apply_eq_inner`: a Riemannian metric of class `C^k` is a nondegenerate metric of class
  `C^k`.
* `isInvertible_inducedFormL_of_apply_eq_inner`: the induced form of an immersion is strong.
* `orthogonalNormalSpace_eq_orthogonalNormalSpace`, `normalPart_eq_starProjection`,
  `mfderiv_tangentialPart_eq_starProjection`: the two splittings agree.
* `normalConnection_eq_immersionNormalConnection`,
  `mfderiv_shapeOperator_eq_immersionShapeOperator`,
  `secondFundamentalForm_apply_eq_immersionSecondFundamentalForm`,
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

variable (J N) in
/-- The inner products of a `C^k` Riemannian tangent bundle form a nondegenerate metric of class
`C^k`. -/
theorem exists_apply_eq_inner (k : ℕ∞ω)
    [IsContMDiffRiemannianBundle J k F (fun y : N ↦ TangentSpace J y)] :
    ∃ g : ContMDiffNondegenerateMetric (I := J) (M := N) k,
      ∀ y (v w : TangentSpace J y), g y v w = inner ℝ v w :=
  ⟨(ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := J) (n := k) (F := F)
      (V := fun y : N ↦ TangentSpace J y)).toNondegenerateMetric, fun _ _ _ ↦
    (ContMDiffRiemannianMetric.toNondegenerateMetric_apply ..).trans
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner_eq_inner ..)⟩

/-- The form induced from a Riemannian metric is strong at a point where the differential is
injective, if the source has a finite-dimensional model space. -/
theorem isInvertible_inducedFormL_of_apply_eq_inner [FiniteDimensional ℝ E]
    (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w)
    (hinj : Function.Injective (mfderiv I J f x)) : (g.inducedFormL I f x).IsInvertible := by
  refine isInvertible_inducedFormL_iff.2
    ((isSymm_inducedForm ..).isRefl.nondegenerate_iff_separatingLeft.2 fun v hv ↦ hinj ?_)
  rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← hg]
  exact (inducedForm_apply ..).symm.trans (hv v)

/-- For a Riemannian metric, the normal space is the orthogonal complement of the range of the
differential. -/
theorem orthogonalNormalSpace_eq_orthogonalNormalSpace
    (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w) :
    g.orthogonalNormalSpace I f x = TauCeti.orthogonalNormalSpace I J f x := by
  ext w
  simp only [mem_orthogonalNormalSpace_iff, TauCeti.mem_orthogonalNormalSpace_iff, hg,
    real_inner_comm]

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
  have h := mem_orthogonalNormalSpace_iff.1 (normalPart_mem hx w) v
  rwa [normalPart_apply, hg] at h

/-- For a Riemannian metric, the normal part is the orthogonal projection to the normal space. -/
theorem normalPart_eq_starProjection
    (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w)
    (hx : (g.inducedFormL I f x).IsInvertible) (w : TangentSpace J (f x)) :
    g.normalPart I f x w = (TauCeti.orthogonalNormalSpace I J f x).starProjection w := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (orthogonalNormalSpace_eq_orthogonalNormalSpace (I := I) hg ▸ normalPart_mem hx w)
    fun n hn ↦ ?_).symm
  rw [← orthogonalNormalSpace_eq_orthogonalNormalSpace (I := I) hg] at hn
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

/-- For a Riemannian metric, the second fundamental form on vector fields is
`TauCeti.immersionSecondFundamentalForm`. -/
theorem secondFundamentalForm_apply_eq_immersionSecondFundamentalForm [IsManifold I 2 M]
    [IsManifold J 2 N] (hg : ∀ v w : TangentSpace J (f x), g (f x) v w = inner ℝ v w)
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    (X : Π y : M, TangentSpace I y) {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    g.secondFundamentalForm I cov f x (X x) (Y x) = immersionSecondFundamentalForm cov f X Y x := by
  rw [secondFundamentalForm_apply hf hx hY, normalPart_eq_starProjection hg hx,
    immersionSecondFundamentalForm_def]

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
    have h1 := secondFundamentalForm_apply_eq_immersionSecondFundamentalForm (cov := cov) hg hf hx
      (FiberBundle.extend E v) hW
    have h2 := immersionSecondFundamentalFormAt_apply (cov := cov) hf hV hW
    simp only [FiberBundle.extend_apply_self] at h1 h2
    exact h1.trans h2.symm
  · rw [secondFundamentalForm_of_not_contMDiffAt hf,
      immersionSecondFundamentalFormAt_of_not_contMDiffAt hf]

end Projection

end TauCeti.Manifold.ContMDiffNondegenerateMetric
