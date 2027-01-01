/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Lie.Exponential.Derivative.Criterion

import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Lie.ModelTransport
import TauCeti.Geometry.Manifold.VectorField.Frame.Bound

/-!
# Smooth orbit maps of continuous representations

Let `G` be a finite-dimensional real Lie group and `π` a representation of `G` by continuous linear
operators on a real topological vector space `V`, with continuous orbit maps. If every vector is
differentiable, that is if the difference quotients `t⁻¹ (π (exp (t X)) v - v)` converge for all `v`
in `V` and `X` in the Lie algebra, with a limit which is linear in `X`, then every vector is smooth.
The space `V` need not be normed; smoothness is tested on continuous linear maps `T` from `V` to
normed spaces, among them the maps to the normed spaces defined by the continuous seminorms of `V`.

The derivative of `g ↦ T (π g v)` along `X` is `g ↦ T (π g (D v X))`, a function of the same form.
It is continuous, so `g ↦ T (π g v)` is differentiable
(`TauCeti.mdifferentiableAt_of_hasDerivAt_mul_mulInvariantExp`), and smoothness follows by
induction.

## Main results

* `ContRepresentation.hasDerivAt_comp_orbit`: the derivative of an orbit map along an exponential
  line, at every point of the group.
* `ContRepresentation.contMDiff_comp_orbit`: orbit maps are smooth if all vectors are
  differentiable.
-/

public section

open Filter Topology TauCeti TauCeti.BoundarylessModel
open scoped ContDiff Manifold

namespace ContRepresentation

section CompApply

variable {R G V F : Type*} [Ring R] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousSMul ℝ V] [Module R V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The composite `T ∘ π y`, which is real linear since it is additive and continuous. -/
private noncomputable def compApply (π : ContRepresentation R G V) (T : V →L[ℝ] F) (y : G) :
    V →L[ℝ] F :=
  ((T : V →+ F).comp (π y : V →+ V)).toRealLinearMap (T.continuous.comp (π y).continuous)

private theorem compApply_apply (π : ContRepresentation R G V) (T : V →L[ℝ] F) (y : G) (v : V) :
    compApply π T y v = T (π y v) := rfl

end CompApply

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousSMul ℝ V] [Module R V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {π : ContRepresentation R G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold BoundarylessModel.interiorChartedSpace

/-- **The derivative of an orbit map along an exponential line.** If the difference quotients
`t⁻¹ (π (exp (t X)) v - v)` converge to `w`, then `g ↦ T (π g v)` has derivative `T (π y w)` at
every `y` along the line `t ↦ y * exp (t X)`, for every continuous real linear map `T` to a normed
space. -/
theorem hasDerivAt_comp_orbit [CompleteSpace E] {v w : V} {X : GroupLieAlgebra I G}
    (h : Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v)) (𝓝[≠] 0) (𝓝 w))
    (T : V →L[ℝ] F) (y : G) :
    HasDerivAt (fun t : ℝ ↦ T (π (y * mulInvariantExp (I := I) (t • X)) v)) (T (π y w)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (((compApply π T y).continuous.tendsto _).comp h).congr fun t ↦ ?_
  simp [compApply_apply, map_smul, map_sub, map_mul]

variable [FiniteDimensional ℝ E] {D : V → GroupLieAlgebra I G →ₗ[ℝ] V}

/-- `contMDiff_comp_orbit` for a boundaryless model with corners. -/
private theorem contMDiff_comp_orbit_of_boundaryless [I.Boundaryless]
    (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hD : ∀ v X, Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v)) (𝓝[≠] 0)
      (𝓝 (D v X))) (T : V →L[ℝ] F) (v : V) :
    ContMDiff I 𝓘(ℝ, F) ∞ fun g ↦ T (π g v) := by
  have hd (v : V) (y : G) : MDifferentiableAt I 𝓘(ℝ, F) (fun g ↦ T (π g v)) y :=
    mdifferentiableAt_of_hasDerivAt_mul_mulInvariantExp
      (f' := fun y ↦ (compApply π T y).toLinearMap ∘ₗ D v)
      (.of_forall fun y X ↦ hasDerivAt_comp_orbit (hD v X) T y)
      fun X ↦ (T.continuous.comp (hπ (D v X))).continuousAt
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  rw [contMDiff_infty]
  intro n
  induction n generalizing v with
  | zero => exact contMDiff_zero_iff.2 (T.continuous.comp (hπ v))
  | succ n ih =>
    refine contMDiffOn_univ.1 ((isLocalFrameOn_mulInvariantVectorField b)
      |>.contMDiffOn_succ_of_frameDeriv isOpen_univ (n := n)
        (fun y _ ↦ (hd v y).mdifferentiableWithinAt) fun j ↦ ?_)
    refine ((ih (D v (b j))).congr fun y ↦ ?_).contMDiffOn
    refine (frameDeriv_apply ..).trans ?_
    exact ((hd v y).hasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero (b j)).unique
      (hasDerivAt_comp_orbit (hD v (b j)) T y)

/-- **Orbit maps are smooth if all vectors are differentiable.** Let `π` be a representation of a
Lie group `G` with continuous orbit maps, such that the difference quotients
`t⁻¹ (π (exp (t X)) v - v)` converge to `D v X`, linear in `X`, for all vectors `v` and all `X` in
the Lie algebra. Then `g ↦ T (π g v)` is smooth for every vector `v` and every continuous real
linear map `T` to a normed space. If `V` itself is normed, `T` may be the identity, and every vector
is smooth in the sense of `ContRepresentation.IsLieSmoothVector`. -/
theorem contMDiff_comp_orbit (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hD : ∀ v X, Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v)) (𝓝[≠] 0)
      (𝓝 (D v X))) (T : V →L[ℝ] F) (v : V) :
    ContMDiff I 𝓘(ℝ, F) ∞ fun g ↦ T (π g v) := by
  -- `G` is isomorphic to a Lie group `G'` with a boundaryless model. Pull `π` back to `G'`.
  let φ : BoundarylessModel I G →* G := (fromInteriorModelHom I (n := ∞)).toMonoidHom
  have hφ : ContMDiff 𝓘(ℝ, E) I ∞ φ := (fromInteriorModelHom I (n := ∞)).contMDiff_toFun
  have : T2Space (BoundarylessModel I G) := 𝓘(ℝ, E).t2Space_of_lieGroup ∞
  have h := contMDiff_comp_orbit_of_boundaryless (I := 𝓘(ℝ, E)) (π := π.restrict φ)
    (D := fun v ↦ D v ∘ₗ (φ.groupLieAlgebraMap 𝓘(ℝ, E) I).toLinearMap)
    (fun v ↦ (hπ v).comp hφ.continuous) (fun v X ↦ by
      refine (hD v (φ.groupLieAlgebraMap 𝓘(ℝ, E) I X)).congr fun t ↦ ?_
      rw [← map_smul, ← φ.map_mulInvariantExp hφ, restrict_apply]) T v
  exact (h.comp (toInteriorModelHom I (n := ∞)).contMDiff_toFun).congr fun g ↦ by
    simp [φ]

end ContRepresentation
