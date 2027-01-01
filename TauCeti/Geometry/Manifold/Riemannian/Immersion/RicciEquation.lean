/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Gauss
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Riemannian

/-!
# The Ricci equation of an immersion

Let `f : M → N` be a map with injective differential at `x` into a Riemannian manifold with a
smooth metric-compatible connection `∇` on `TN`. For a field `ν` along `f` and a vector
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

It is the positive-definite case of the Ricci equation
`TauCeti.Manifold.ContMDiffNondegenerateMetric.normalPart_curvatureTensor` of a nondegenerate metric
of any signature, where the normal part of `R^N(df X, df Y) η` contains the second fundamental form
at `(X, A_η Y)` and `(Y, A_η X)`. Paired with `ξ`, these terms are expressed by the shape operator
of `ξ` through the Weingarten equation, which uses that `∇` is compatible with the metric. The
normal connections and shape operators of the two theories agree by
`TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Riemannian`.

When `M` carries a metric for which `df_x` is isometric and `∇` is torsion-free, the shape-operator
terms combine into the commutator `⁅S_η, S_ξ⁆ = S_η S_ξ - S_ξ S_η` of the pointwise shape operators
`S_ν : T_x M → T_x M` (`TauCeti.immersionShapeOperatorAt`,
`TauCeti.inner_immersionShapeOperator_sub_inner_immersionShapeOperator`). For `η` also normal near
`x` the Ricci equation then reads

`⟪R^⊥(X, Y) η, ξ⟫ = ⟪R^N(df X, df Y) η, ξ⟫ + ⟪⁅S_η, S_ξ⁆ X, Y⟫`,

with `R^⊥(X, Y) η = ∇^⊥_X ∇^⊥_Y η - ∇^⊥_Y ∇^⊥_X η - ∇^⊥_[X, Y] η`.

## Main results

* `TauCeti.inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add`: the Ricci
  equation.
* `TauCeti.inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add_lie`: the Ricci
  equation with the commutator of shape operators.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 8 (the fundamental equations of a submanifold), whose sign conventions are followed
  here.
-/

public section

open Bundle Filter Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open CovariantDerivative TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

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

/-- **The Ricci equation.** Let `∇` be a smooth metric-compatible connection on `TN`, `f` a map
with injective differential at `x`, `η` a field along `f` which is `C²` at `x` (so `f` is
`C²` there too), `ξ` a field along `f` with a differentiable reading at `x` which is normal near
`x`, and `X`, `Y` vector fields differentiable at `x`. Then at `x`, the curvature of the normal
connection `∇^⊥` satisfies
`⟪∇^⊥_X ∇^⊥_Y η - ∇^⊥_Y ∇^⊥_X η - ∇^⊥_[X, Y] η, ξ⟫ = ⟪R^N(df X, df Y) η, ξ⟫ + ⟪A_η Y, A_ξ X⟫ -
⟪A_η X, A_ξ Y⟫`, where `A` is the shape operator `TauCeti.immersionShapeOperator`. -/
theorem inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (hinj : Function.Injective (mfderiv I J f x))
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
  let g := ofRiemannianBundle J N 1
  have hg : ∀ y (v w : TangentSpace J y), g y v w = inner ℝ v w := ofRiemannianBundle_apply J N
  have : IsManifold I 1 M := .of_le one_le_two
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov ∞).one_of_contMDiff
  have hf : ContMDiffAt I J 2 f x := (contMDiffAt_proj (TangentSpace J)).comp x hη
  have hx := isInvertible_inducedFormL_of_apply_eq_inner (I := I) (hg (f x)) hinj
  have hbase := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hξd : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ξ y)) x :=
    (mdifferentiableAt_sectionCoord_iff f ξ (hf.mdifferentiableAt two_ne_zero) hbase).1 hξ
  have hξg : ∀ᶠ y in 𝓝 x, ξ y ∈ g.orthogonalNormalSpace I f y := hξn.mono fun y hy ↦ by
    rwa [orthogonalNormalSpace_eq_orthogonalNormalSpace (hg (f y))]
  -- The two normal connections agree near `x`, hence so do their derivatives at `x`.
  have hN (Z W : Π y : M, TangentSpace I y) :
      g.normalConnection I cov f (fun y ↦ g.normalConnection I cov f η y (Z y)) x (W x) =
        immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η Z y) W x := by
    rw [← normalConnection_eq_immersionNormalConnection (hg (f x)) hx, normalConnection_apply,
      normalConnection_apply, cov.alongMap_congr f _ ?_]
    filter_upwards [eventually_isInvertible_inducedFormL (hf.of_le one_le_two) hx] with y hy
    exact normalConnection_eq_immersionNormalConnection (hg (f y)) hy η Z
  -- The Weingarten equation turns the second fundamental form into the shape operator of `ξ`.
  have hS (Z W : Π y : M, TangentSpace I y) :
      g (f x) (g.secondFundamentalForm I cov f x (Z x) (g.shapeOperator I cov f η x (W x))) (ξ x) =
        inner ℝ (immersionShapeOperator cov f η W x) (immersionShapeOperator cov f ξ Z x) := by
    rw [← apply_mfderiv_shapeOperator ((isMetricCompatible_iff_of_apply_eq_inner hg).2 hcov)
        one_ne_zero hf hx hξd hξg, hg, real_inner_comm,
      mfderiv_shapeOperator_eq_immersionShapeOperator (hg (f x)) hx,
      mfderiv_shapeOperator_eq_immersionShapeOperator (hg (f x)) hx]
  have h := congrArg (fun w ↦ g (f x) w (ξ x))
    (normalPart_curvatureTensor (cov := cov) one_ne_zero hx hη hX hY)
  simp only [apply_normalPart_of_mem hξg.self_of_nhds, map_add, map_sub, add_apply, sub_apply,
    hN, hS] at h
  rw [hg, hg, hg, hg, normalConnection_eq_immersionNormalConnection (hg (f x)) hx η
    (mlieBracket I X Y)] at h
  rw [inner_sub_left, inner_sub_left, h]
  ring

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- **The Ricci equation with the commutator of shape operators.** Let `∇` be a smooth
metric-compatible torsion-free connection on `TN` (the Levi-Civita connection), `M` carry a metric
for which `df_x` is isometric, `η` a field along `f` which is `C²` at `x` and normal near `x`,
`ξ` a field along `f` with a differentiable reading at `x` which is normal near `x`, and `X`, `Y`
vector fields differentiable at `x`. Then at `x`,
`⟪R^⊥(X, Y) η, ξ⟫ = ⟪R^N(df X, df Y) η, ξ⟫ + ⟪⁅S_η, S_ξ⁆ X, Y⟫`, where
`R^⊥(X, Y) η = ∇^⊥_X ∇^⊥_Y η - ∇^⊥_Y ∇^⊥_X η - ∇^⊥_[X, Y] η`. -/
theorem inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add_lie
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree)
    (hg : ∀ v w : TangentSpace I x, ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {η ξ : Π y : M, TangentSpace J (f y)}
    (hη : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (η y)) x)
    (hηn : ∀ᶠ y in 𝓝 x, η y ∈ orthogonalNormalSpace I J f y)
    (hξ : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f ξ (f x)) x)
    (hξn : ∀ᶠ y in 𝓝 x, ξ y ∈ orthogonalNormalSpace I J f y)
    {X Y : Π y : M, TangentSpace I y}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x) :
    ⟪immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η Y y) X x -
          immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η X y) Y x -
          immersionNormalConnection cov f η (mlieBracket I X Y) x, ξ x⟫_ℝ =
      ⟪cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) (η x), ξ x⟫_ℝ +
        ⟪⁅immersionShapeOperatorAt (I := I) cov f x (η x),
            immersionShapeOperatorAt (I := I) cov f x (ξ x)⁆ (X x), Y x⟫_ℝ := by
  have hinj : Function.Injective (mfderiv I J f x) :=
    ((mfderiv I J f x).toLinearMap.isometryOfInner hg).injective
  have hf : ContMDiffAt I J 2 f x := (contMDiffAt_proj (TangentSpace J)).comp x hη
  have hηd := mdifferentiableAt_sectionCoord f η (hη.mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))
  rw [inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add hcov hinj hη hξ hξn hX
    hY, add_sub_assoc,
    inner_immersionShapeOperator_sub_inner_immersionShapeOperator hcov ht hf hg hηd hηn hξ hξn]

end TauCeti
