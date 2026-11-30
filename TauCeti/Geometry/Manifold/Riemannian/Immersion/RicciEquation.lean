/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Metric

/-!
# The Ricci equation of an immersion

Let `f : M → N` be a map into a Riemannian manifold with a smooth metric-compatible connection
`∇` on `TN`, `C²` at `x` with injective differential there. For a field `ν` along `f` and a vector
field `X` on `M`, write `∇^⊥_X ν = (∇_X ν)^⊥` for the normal connection
(`TauCeti.immersionNormalConnection`) and `A_ν X = -(∇_X ν)^⊤` for the shape operator
(`TauCeti.immersionShapeOperator`), whose values lie in `range df ⊆ TN`. The **Ricci equation**
(`TauCeti.inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add`) computes the
curvature of the normal connection: for fields `η`, `ξ` along `f`, `ξ` normal near `x`, and vector
fields `X`, `Y`,

`⟪∇^⊥_X ∇^⊥_Y η - ∇^⊥_Y ∇^⊥_X η - ∇^⊥_[X, Y] η, ξ⟫ = ⟪R^N(df X, df Y) η, ξ⟫`
`  + ⟪A_η Y, A_ξ X⟫ - ⟪A_η X, A_ξ Y⟫`

at `x`, with Lee's sign convention `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z`. Neither a
metric on `M` nor a torsion hypothesis on `∇` is used, and `η` need not be normal.

The proof applies the commutator identity for covariant differentiation along `f`
(`CovariantDerivative.alongMap_alongMap_sub_alongMap_alongMap`) to `η`, and splits
`∇_Y η = ∇^⊥_Y η - A_η Y` by the Weingarten decomposition
(`TauCeti.neg_immersionShapeOperator_add_immersionNormalConnection`). Both pieces are
differentiable at `x` (`TauCeti.mdifferentiableAt_immersionNormalConnection` and
`TauCeti.mdifferentiableAt_immersionShapeOperator`). Paired with `ξ`, the derivative of
`∇^⊥_Y η` gives the normal connection term, and the derivative of the tangent field `A_η Y` gives
`-⟪A_η Y, ∇_X ξ⟫ = ⟪A_η Y, A_ξ X⟫` by the metric product rule along `f`, since `⟪A_η Y, ξ⟫`
vanishes near `x`.

## Main results

* `TauCeti.inner_alongMap_alongMap_eq_inner_immersionNormalConnection_sub`: the normal part of
  `∇_X ∇_Y η` is `∇^⊥_X ∇^⊥_Y η` plus a shape operator term.
* `TauCeti.inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add`: the Ricci
  equation.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 8 (the fundamental equations of a submanifold), the convention reference of the
  RiemannianGeometry roadmap.
-/

public section

open Bundle Filter Manifold VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {f : M → N} {x : M}

/-- **The normal part of a second covariant derivative along an immersion.** Let `∇` be a smooth
metric-compatible connection on `TN`, `f` a map `C²` at `x` with injective differential there,
`η` a field along `f` which is `C²` at `x`, `ξ` a field along `f` with a differentiable reading
at `x` which is normal near `x`, and `Y` a vector field differentiable at `x`. Then for every
vector field `X`, `⟪∇_X ∇_Y η, ξ⟫ = ⟪∇^⊥_X ∇^⊥_Y η, ξ⟫ - ⟪A_η Y, A_ξ X⟫` at `x`. -/
theorem inner_alongMap_alongMap_eq_inner_immersionNormalConnection_sub
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (hf : ContMDiffAt I J 2 f x) (hinj : Function.Injective (mfderiv I J f x))
    {η ξ : Π y : M, TangentSpace J (f y)}
    (hη : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (η y)) x)
    (hξ : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f ξ (f x)) x)
    (hξn : ∀ᶠ y in 𝓝 x, ξ y ∈ orthogonalNormalSpace I J f y)
    (X : Π y : M, TangentSpace I y) {Y : Π y : M, TangentSpace I y}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x) :
    inner ℝ (cov.alongMap I f (fun y ↦ cov.alongMap I f η y (Y y)) x (X x)) (ξ x) =
      inner ℝ (immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η Y y) X x)
          (ξ x) -
        inner ℝ (immersionShapeOperator cov f η Y x) (immersionShapeOperator cov f ξ X x) := by
  have hξx : ξ x ∈ orthogonalNormalSpace I J f x := hξn.self_of_nhds
  have hf1 : MDifferentiableAt I J f x := hf.mdifferentiableAt (by simp)
  have hbase := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hNd := mdifferentiableAt_sectionCoord f _ (mdifferentiableAt_immersionNormalConnection
    (cov := cov) (n := ∞) (by simp) hf hinj hη hY) hbase
  have hAd := mdifferentiableAt_sectionCoord f _ (mdifferentiableAt_immersionShapeOperator
    (cov := cov) (n := ∞) (by simp) hf hinj hη hY) hbase
  -- The Weingarten decomposition `∇_Y η = ∇^⊥_Y η - A_η Y`.
  have hsplit : (fun y ↦ cov.alongMap I f η y (Y y)) =
      (fun y ↦ immersionNormalConnection cov f η Y y) -
        fun y ↦ immersionShapeOperator cov f η Y y := by
    funext y
    rw [Pi.sub_apply, ← neg_immersionShapeOperator_add_immersionNormalConnection η Y y]
    abel
  rw [hsplit, cov.alongMap_sub f _ _ hNd hAd, sub_apply, inner_sub_left,
    ← inner_immersionNormalConnection_of_mem _ X hξx]
  -- The tangent field `A_η Y` is orthogonal to `ξ` near `x`.
  have h0 : (fun y ↦ inner ℝ (immersionShapeOperator cov f η Y y) (ξ y)) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hξn] with y hy
    exact inner_immersionShapeOperator_eq_zero_of_mem η Y hy
  have hd := hcov.mvfderiv_inner_alongMap hf1 hAd hξ (X x)
  rw [h0.mvfderiv_eq, mvfderiv_const, zero_apply] at hd
  -- The tangent vector `A_η Y` pairs with `∇_X ξ` only through its tangential part `-A_ξ X`.
  rw [← neg_immersionShapeOperator_add_immersionNormalConnection ξ X x, inner_add_right,
    inner_neg_right,
    inner_immersionShapeOperator_eq_zero_of_mem η Y (immersionNormalConnection_mem ξ X x)] at hd
  linarith

/-- **The Ricci equation.** Let `∇` be a smooth metric-compatible connection on `TN`, `f` a map
`C²` at `x` with injective differential there, `η` a field along `f` which is `C²` at `x`, `ξ` a
field along `f` with a differentiable reading at `x` which is normal near `x`, and `X`, `Y` vector
fields differentiable at `x`. Then at `x`, the curvature of the normal connection `∇^⊥` satisfies
`⟪∇^⊥_X ∇^⊥_Y η - ∇^⊥_Y ∇^⊥_X η - ∇^⊥_[X, Y] η, ξ⟫ = ⟪R^N(df X, df Y) η, ξ⟫ + ⟪A_η Y, A_ξ X⟫ -
⟪A_η X, A_ξ Y⟫`, where `A` is the shape operator `TauCeti.immersionShapeOperator`. -/
theorem inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (hf : ContMDiffAt I J 2 f x) (hinj : Function.Injective (mfderiv I J f x))
    {η ξ : Π y : M, TangentSpace J (f y)}
    (hη : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (η y)) x)
    (hξ : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f ξ (f x)) x)
    (hξn : ∀ᶠ y in 𝓝 x, ξ y ∈ orthogonalNormalSpace I J f y)
    {X Y : Π y : M, TangentSpace I y}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x) :
    inner ℝ (immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η Y y) X x -
          immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η X y) Y x -
          immersionNormalConnection cov f η (mlieBracket I X Y) x) (ξ x) =
      inner ℝ (cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) (η x))
          (ξ x) +
        inner ℝ (immersionShapeOperator cov f η Y x) (immersionShapeOperator cov f ξ X x) -
        inner ℝ (immersionShapeOperator cov f η X x) (immersionShapeOperator cov f ξ Y x) := by
  have hξx : ξ x ∈ orthogonalNormalSpace I J f x := hξn.self_of_nhds
  rw [← cov.alongMap_alongMap_sub_alongMap_alongMap hη hX hY,
    inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
    inner_alongMap_alongMap_eq_inner_immersionNormalConnection_sub hcov hf hinj hη hξ hξn X hY,
    inner_alongMap_alongMap_eq_inner_immersionNormalConnection_sub hcov hf hinj hη hξ hξn Y hX,
    inner_immersionNormalConnection_of_mem η (mlieBracket I X Y) hξx]
  ring

end TauCeti
