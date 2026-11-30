/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.RicciEquation
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten

/-!
# The Ricci equation with the commutator of shape operators

Let `f : M → N` be a map into a Riemannian manifold with a metric-compatible connection `∇`, and
let `M` carry a metric for which `df_x` is isometric. For a field `ν` along `f`, normal near `x`,
the field-level shape operator `A_ν X = -(∇_X ν)^⊤` (`TauCeti.immersionShapeOperator`), a vector
in `T_{f x} N`, is the image under `df_x` of the pointwise shape operator
`S_ν : T_x M → T_x M` (`TauCeti.immersionShapeOperatorAt`), defined by `⟪S_ν v, w⟫ = ⟪B(v, w), ν⟫`
(`TauCeti.immersionShapeOperator_eq_mfderiv_immersionShapeOperatorAt`).

For a torsion-free `∇` the shape operators are self-adjoint, and the shape-operator terms of the
Ricci equation combine into the commutator `⁅S_η, S_ξ⁆ = S_η S_ξ - S_ξ S_η`
(`TauCeti.inner_immersionShapeOperator_sub_inner_immersionShapeOperator`):

`⟪A_η Y, A_ξ X⟫ - ⟪A_η X, A_ξ Y⟫ = ⟪⁅S_η, S_ξ⁆ X, Y⟫`.

So the **Ricci equation** reads, for fields `η`, `ξ` normal near `x`,

`⟪R^⊥(X, Y) η, ξ⟫ = ⟪R^N(df X, df Y) η, ξ⟫ + ⟪⁅S_η, S_ξ⁆ X, Y⟫`

(`TauCeti.inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add_lie`), with
`R^⊥(X, Y) η = ∇^⊥_X ∇^⊥_Y η - ∇^⊥_Y ∇^⊥_X η - ∇^⊥_[X, Y] η`, the form pinned by the
RiemannianGeometry roadmap (R5a).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 8 (the fundamental equations of a submanifold), the convention reference of the
  RiemannianGeometry roadmap.
-/

public section

open Bundle Filter Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

section ShapeOperator

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsManifold J 2 N] [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)} {f : M → N} {x : M}

/-- **The field-level shape operator is the image of the pointwise one.** For a metric-compatible
connection, a map `f` which is `C²` at `x`, a metric on `M` for which `df_x` is isometric, and a
field `ν` along `f` normal near `x` with a differentiable reading at `x`, the shape operator
`A_ν X = -(∇_X ν)^⊤` at `x` is `df_x (S_ν (X x))`, where `S_ν` is the pointwise shape operator of
`ν x`. -/
theorem immersionShapeOperator_eq_mfderiv_immersionShapeOperatorAt
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (hf : ContMDiffAt I J 2 f x)
    (hg : ∀ v w : TangentSpace I x, ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {ν : Π y : M, TangentSpace J (f y)}
    (hν : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f ν (f x)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ orthogonalNormalSpace I J f y) (X : Π y : M, TangentSpace I y) :
    immersionShapeOperator cov f ν X x =
      mfderiv I J f x (immersionShapeOperatorAt (I := I) cov f x (ν x) (X x)) := by
  obtain ⟨u, hu⟩ := immersionShapeOperator_mem (cov := cov) ν X x
  have hA : ∀ w, ⟪immersionShapeOperator cov f ν X x, mfderiv I J f x w⟫_ℝ =
      ⟪immersionSecondFundamentalFormAt cov f x (X x) w, ν x⟫_ℝ := fun w ↦ by
    have hN : ⟪immersionNormalConnection cov f ν X x, mfderiv I J f x w⟫_ℝ = 0 :=
      inner_coe_orthogonalNormalSpace_mfderiv ⟨_, immersionNormalConnection_mem ν X x⟩ w
    have h := inner_alongMap_mfderiv_of_eventually_mem hcov hf hν hνn (X x) w
    rw [← neg_immersionShapeOperator_add_immersionNormalConnection ν X x, inner_add_left,
      inner_neg_left, hN, add_zero] at h
    linarith
  have hS : ∀ w, ⟪mfderiv I J f x (immersionShapeOperatorAt (I := I) cov f x (ν x) (X x)),
      mfderiv I J f x w⟫_ℝ = ⟪immersionSecondFundamentalFormAt cov f x (X x) w, ν x⟫_ℝ :=
    fun w ↦ by rw [hg, inner_immersionShapeOperatorAt]
  have hu' : mfderiv I J f x u = immersionShapeOperator cov f ν X x := hu
  set s := immersionShapeOperatorAt (I := I) cov f x (ν x) (X x)
  have h0 : ⟪u - s, u - s⟫_ℝ = 0 :=
    calc ⟪u - s, u - s⟫_ℝ = ⟪mfderiv I J f x u - mfderiv I J f x s,
        mfderiv I J f x (u - s)⟫_ℝ := by rw [← map_sub, hg]
      _ = 0 := by rw [inner_sub_left, hu', hA, hS, sub_self]
  rw [← hu', sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 h0)]

/-- **The shape-operator terms of the Ricci equation are a commutator.** For a metric-compatible
torsion-free connection, a map `f` which is `C²` at `x`, a metric on `M` for which `df_x` is
isometric, and fields `η`, `ξ` along `f` normal near `x` with differentiable readings at `x`,
`⟪A_η Y, A_ξ X⟫ - ⟪A_η X, A_ξ Y⟫ = ⟪⁅S_η, S_ξ⁆ X, Y⟫` at `x`. -/
theorem inner_immersionShapeOperator_sub_inner_immersionShapeOperator
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiffAt I J 2 f x)
    (hg : ∀ v w : TangentSpace I x, ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {η ξ : Π y : M, TangentSpace J (f y)}
    (hη : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f η (f x)) x)
    (hηn : ∀ᶠ y in 𝓝 x, η y ∈ orthogonalNormalSpace I J f y)
    (hξ : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f ξ (f x)) x)
    (hξn : ∀ᶠ y in 𝓝 x, ξ y ∈ orthogonalNormalSpace I J f y) (X Y : Π y : M, TangentSpace I y) :
    ⟪immersionShapeOperator cov f η Y x, immersionShapeOperator cov f ξ X x⟫_ℝ -
        ⟪immersionShapeOperator cov f η X x, immersionShapeOperator cov f ξ Y x⟫_ℝ =
      ⟪⁅immersionShapeOperatorAt (I := I) cov f x (η x),
          immersionShapeOperatorAt (I := I) cov f x (ξ x)⁆ (X x), Y x⟫_ℝ := by
  simp only [immersionShapeOperator_eq_mfderiv_immersionShapeOperatorAt hcov hf hg hη hηn,
    immersionShapeOperator_eq_mfderiv_immersionShapeOperatorAt hcov hf hg hξ hξn, hg,
    Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, inner_sub_left]
  rw [isSymmetric_immersionShapeOperatorAt ht (η x), real_inner_comm,
    isSymmetric_immersionShapeOperatorAt ht (ξ x)
      (immersionShapeOperatorAt (I := I) cov f x (η x) (X x)),
    real_inner_comm (Y x)]

end ShapeOperator

section Ricci

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [T2Space N] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {f : M → N} {x : M}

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
  have hinj : Function.Injective (mfderiv I J f x) := by
    intro v w hvw
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← hg, map_sub, hvw, sub_self, inner_zero_left]
  have hf : ContMDiffAt I J 2 f x := (contMDiffAt_proj (TangentSpace J)).comp x hη
  have hηd := mdifferentiableAt_sectionCoord f η (hη.mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))
  rw [inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add hcov hinj hη hξ hξn hX
    hY, add_sub_assoc,
    inner_immersionShapeOperator_sub_inner_immersionShapeOperator hcov ht hf hg hηd hηn hξ hξn]

end Ricci

end TauCeti
