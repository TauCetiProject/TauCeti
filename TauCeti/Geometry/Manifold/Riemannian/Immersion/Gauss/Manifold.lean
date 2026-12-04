/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.InducedConnection
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Norm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent
/-!
# The Gauss and Codazzi equations for an isometric immersion into a Riemannian manifold

Let `f : M → N` be a map of Riemannian manifolds which is `C³` and preserves inner products on
an open set `U ∋ x`, `∇^M` the Levi-Civita connection of `M`, `∇^N` a smooth metric-compatible
torsion-free connection on `TN` (the Levi-Civita connection of `N`), and `B` the second
fundamental form of `f` (`TauCeti.immersionSecondFundamentalFormAt`). The **Gauss equation**
compares the curvature tensors `R^M` and `R^N`: for tangent vectors `u, v, w, z` at `x`,

`⟪R^M(u, v) w, z⟫ = ⟪R^N(df u, df v) df w, df z⟫ + ⟪B(u, z), B(v, w)⟫ - ⟪B(u, w), B(v, z)⟫`

(`TauCeti.inner_curvatureTensor_eq_inner_curvatureTensor_add`), with Lee's sign convention
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z` for both curvature tensors. Its sectional
contraction expresses the sectional curvature of `M` on `u, v` as that of `N` on `df u, df v` plus
`(⟪B(u, u), B(v, v)⟫ - ‖B(u, v)‖²) / det Gram(u, v)`
(`TauCeti.sectionalCurvature_eq_sectionalCurvature_add`).

The **Codazzi equation** (`TauCeti.inner_curvatureTensor_eq_inner_codazzi`) computes the normal
part of the ambient curvature: for vector fields `X, Y, Z` smooth on `U`, the normal part of
`R^N(df X, df Y) df Z` at `x` is `(∇^⊥_X B)(Y, Z) - (∇^⊥_Y B)(X, Z)`, where
`(∇^⊥_X B)(Y, Z) = ∇^⊥_X (B(Y, Z)) - B(∇^M_X Y, Z) - B(Y, ∇^M_X Z)` and `∇^⊥` is the normal
connection `TauCeti.immersionNormalConnection`.

Both proofs apply the commutator identity for covariant differentiation along `f`
(`CovariantDerivative.alongMap_alongMap_sub_alongMap_alongMap`) to the field `df Z`, and expand
`∇^N_Y (df Z) = df (∇^M_Y Z) + B(Y, Z)` near `x` by the Gauss formula
(`TauCeti.alongMap_mfderiv_eq_mfderiv_add_immersionSecondFundamentalForm`). For the Gauss
equation, pairing with `df W`, the tangential terms give `R^M` by the induced Levi-Civita identity
(`CovariantDerivative.IsLeviCivitaConnection.inner_apply_eq_inner_alongMap`), and the normal terms
give `-⟪B(Y, Z), B(X, W)⟫` by metric compatibility along `f`, since `B(Y, Z)` is orthogonal to
`df W`. For the Codazzi equation, pairing with a normal vector keeps the normal terms. For a flat
ambient inner product space the Gauss equation is
`TauCeti.inner_curvatureTensor_eq_secondFundamentalForm`.

## Main results

* `TauCeti.inner_curvatureOperator_eq_inner_curvatureTensor_add`: the Gauss equation for vector
  fields `X, Y, Z` smooth near the point and `W` differentiable at it.
* `TauCeti.inner_curvatureTensor_eq_inner_curvatureTensor_add`: the pointwise Gauss equation.
* `TauCeti.sectionalCurvature_eq_sectionalCurvature_add`: the sectional curvatures of `M` and `N`.
* `TauCeti.inner_curvatureTensor_eq_inner_codazzi`: the Codazzi equation.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 7–8 (curvature and submanifolds), the convention reference of the
  RiemannianGeometry roadmap.
-/

public section

open Bundle FiberBundle Manifold Filter VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [CovariantDerivative.ContMDiffCovariantDerivative covM ∞]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {f : M → N} {U : Set M} {x : M}

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- A vector field smooth on an open set `U ∋ x` is differentiable at `x`. -/
private theorem mdifferentiableAt_of_contMDiffOn (hU : IsOpen U) (hxU : x ∈ U)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff[U] ∞ (T% V)) : MDiffAt (T% V) x :=
  ((hV x hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [T2Space N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- For `f` which is `C³` and a vector field `Z` smooth on an open set `U ∋ x`, the field `df Z`
along `f` is `C²` at `x` as a map into `TN`. -/
private theorem contMDiffAt_mfderiv_apply (hU : IsOpen U) (hxU : x ∈ U)
    (hf : ContMDiffOn I J 3 f U) {Z : Π y : M, TangentSpace I y} (hZ : CMDiff[U] ∞ (T% Z)) :
    ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Z y))) x :=
  (hf.contMDiffAt (hU.mem_nhds hxU)).mfderiv_apply_sectionAlong (b := id)
    (((hZ x hxU).contMDiffAt (hU.mem_nhds hxU)).of_le (by simp)) (by norm_num)

/-- For a `C³` isometric immersion on an open set `U ∋ x` and fields smooth on `U`, the second
fundamental form `B(Y, Z)` has a differentiable reading in the chart at `f x`, and
`∇^N_X ∇^N_Y (df Z) = ∇^N_X (df (∇^M_Y Z)) + ∇^N_X B(Y, Z)` at `x`. -/
private theorem alongMap_alongMap_mfderiv_eq_add (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J 3 f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y Z : Π y : M, TangentSpace I y} (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f
      (fun y ↦ immersionSecondFundamentalForm cov f Y Z y) (f x)) x ∧
    cov.alongMap I f
        (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) x (X x) =
      cov.alongMap I f (fun y ↦ mfderiv I J f y (covM Z y (Y y))) x (X x) +
        cov.alongMap I f (fun y ↦ immersionSecondFundamentalForm cov f Y Z y) x (X x) := by
  have hx : U ∈ 𝓝 x := hU.mem_nhds hxU
  have hYZ : CMDiff[U] ∞ (T% fun y ↦ covM Z y (Y y)) :=
    covM.contMDiffOn_apply hU hY (by simpa using hZ)
  -- The Gauss formula holds at every point of `U`.
  have hGF : (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) =ᶠ[𝓝 x]
      (fun y ↦ mfderiv I J f y (covM Z y (Y y))) +
        fun y ↦ immersionSecondFundamentalForm cov f Y Z y := by
    filter_upwards [hx] with y hy
    have hyU : U ∈ 𝓝 y := hU.mem_nhds hy
    exact alongMap_mfderiv_eq_mfderiv_add_immersionSecondFundamentalForm h hcov ht
      ((hf.contMDiffAt hyU).of_le (by norm_num)) (eventually_of_mem hyU hg)
      (mdifferentiableAt_of_contMDiffOn hU hy hY) (mdifferentiableAt_of_contMDiffOn hU hy hZ)
  have hDYT : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f
      (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) (f x)) x :=
    mdifferentiableAt_sectionCoord f _
      (cov.mdifferentiableAt_alongMap_apply (n := ∞) (by simp)
        (contMDiffAt_mfderiv_apply hU hxU hf hZ) (mdifferentiableAt_of_contMDiffOn hU hxU hY))
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))
  have hdYZ := ContMDiffAt.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt
    (hf.contMDiffAt hx) (by norm_num) (mdifferentiableAt_of_contMDiffOn hU hxU hYZ)
  have hB : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f
      (fun y ↦ immersionSecondFundamentalForm cov f Y Z y) (f x)) x := by
    refine (hDYT.sub hdYZ).congr_of_eventuallyEq (hGF.mono fun y hy ↦ ?_)
    beta_reduce at hy
    rw [Pi.sub_apply, sectionCoord_apply, sectionCoord_apply, sectionCoord_apply, hy,
      Pi.add_apply, map_add, add_sub_cancel_left]
  refine ⟨hB, ?_⟩
  rw [cov.alongMap_congr f _ hGF, cov.alongMap_add f _ _ hdYZ hB, add_apply]

/-- **The covariant derivative of the Gauss formula, paired with `df W`.** For a `C³` isometric
immersion on an open set `U ∋ x`, fields `Y, Z` smooth on `U`, a field `W` differentiable at `x`
and any field `X`,
`⟪∇^N_X ∇^N_Y (df Z), df W⟫ = ⟪∇^M_X ∇^M_Y Z, W⟫ - ⟪B(Y, Z), B(X, W)⟫` at `x`. -/
private theorem inner_alongMap_alongMap_mfderiv (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J 3 f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y Z W : Π y : M, TangentSpace I y} (hY : CMDiff[U] ∞ (T% Y))
    (hZ : CMDiff[U] ∞ (T% Z)) (hW : MDiffAt (T% W) x) :
    inner ℝ (cov.alongMap I f
        (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) x (X x))
        (mfderiv I J f x (W x)) =
      inner ℝ (covM (fun y ↦ covM Z y (Y y)) x (X x)) (W x) -
        inner ℝ (immersionSecondFundamentalForm cov f Y Z x)
          (immersionSecondFundamentalForm cov f X W x) := by
  have hx : U ∈ 𝓝 x := hU.mem_nhds hxU
  have hf2 : ContMDiffAt I J 2 f x := (hf.contMDiffAt hx).of_le (by norm_num)
  obtain ⟨hB, hsplit⟩ := alongMap_alongMap_mfderiv_eq_add (X := X) h hcov ht hU hxU hf hg hY hZ
  -- The induced Levi-Civita identity only sees `X x`, so it is applied to a smooth extension.
  have hind := h.inner_apply_eq_inner_alongMap hcov ht hf2 (eventually_of_mem hx hg)
    (X := extend E (X x)) (mdifferentiableAt_extend I E (X x))
    (mdifferentiableAt_of_contMDiffOn hU hxU (covM.contMDiffOn_apply hU hY (by simpa using hZ)))
    (W x)
  simp only [extend_apply_self] at hind
  rw [hsplit, inner_add_left, ← hind]
  -- The normal term, by the Weingarten equation for the normal field `B(Y, Z)`.
  rw [← neg_immersionShapeOperator_add_immersionNormalConnection
      (fun y ↦ immersionSecondFundamentalForm cov f Y Z y), inner_add_left, inner_neg_left,
    inner_coe_orthogonalNormalSpace_mfderiv ⟨_, immersionNormalConnection_mem _ X x⟩, add_zero,
    inner_immersionShapeOperator_mfderiv hcov (hf2.mdifferentiableAt (by simp)) hB
      (.of_forall fun y ↦ immersionSecondFundamentalForm_mem Y Z y) X
      (ContMDiffAt.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt hf2 le_rfl hW),
    real_inner_comm (immersionSecondFundamentalForm cov f X W x), sub_eq_add_neg]

/-- **The Gauss equation for vector fields.** Let `f : M → N` be a map which is `C³` and whose
differential preserves inner products on an open set `U ∋ x`, `∇^M` the Levi-Civita connection of
`M` and `∇^N` a smooth metric-compatible torsion-free connection on `N`. For vector fields
`X, Y, Z` on `M` which are smooth on `U` and a vector field `W` differentiable at `x`, at `x`,
`⟪R^M(X, Y) Z, W⟫ = ⟪R^N(df X, df Y) df Z, df W⟫ + ⟪B(X, W), B(Y, Z)⟫ - ⟪B(X, Z), B(Y, W)⟫`. -/
theorem inner_curvatureOperator_eq_inner_curvatureTensor_add (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J 3 f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y Z W : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    (hZ : CMDiff[U] ∞ (T% Z)) (hW : MDiffAt (T% W) x) :
    inner ℝ (covM.curvatureOperator X Y Z x) (W x) =
      inner ℝ (cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x))
          (mfderiv I J f x (Z x))) (mfderiv I J f x (W x)) +
        inner ℝ (immersionSecondFundamentalForm cov f X W x)
          (immersionSecondFundamentalForm cov f Y Z x) -
        inner ℝ (immersionSecondFundamentalForm cov f X Z x)
          (immersionSecondFundamentalForm cov f Y W x) := by
  have hx : U ∈ 𝓝 x := hU.mem_nhds hxU
  have hf2 : ContMDiffAt I J 2 f x := (hf.contMDiffAt hx).of_le (by norm_num)
  have hd {V : Π y : M, TangentSpace I y} (hV : CMDiff[U] ∞ (T% V)) : MDiffAt (T% V) x :=
    mdifferentiableAt_of_contMDiffOn hU hxU hV
  have hT := contMDiffAt_mfderiv_apply hU hxU hf hZ
  -- The bracket direction, extended to a field.
  let L : Π y : M, TangentSpace I y := extend E (mlieBracket I X Y x)
  have hL : MDiffAt (T% L) x := mdifferentiableAt_extend I E _
  have hLx : L x = mlieBracket I X Y x := by simp [L]
  have h3 := h.inner_apply_eq_inner_alongMap hcov ht hf2 (eventually_of_mem hx hg) hL (hd hZ) (W x)
  rw [hLx] at h3
  rw [← cov.alongMap_alongMap_sub_alongMap_alongMap hT (hd hX) (hd hY), inner_sub_left,
    inner_sub_left, inner_alongMap_alongMap_mfderiv (X := X) h hcov ht hU hxU hf hg hY hZ hW,
    inner_alongMap_alongMap_mfderiv (X := Y) h hcov ht hU hxU hf hg hX hZ hW, ← h3,
    CovariantDerivative.curvatureOperator_apply, inner_sub_left, inner_sub_left,
    real_inner_comm (immersionSecondFundamentalForm cov f X W x)]
  ring

/-- **The Gauss equation.** Let `f : M → N` be a map which is `C³` and whose differential
preserves inner products on an open set `U ∋ x`, `∇^M` the Levi-Civita connection of `M` and `∇^N`
a smooth metric-compatible torsion-free connection on `N`, with second fundamental form `B`. For
tangent vectors `u, v, w, z` at `x`,
`⟪R^M(u, v) w, z⟫ = ⟪R^N(df u, df v) df w, df z⟫ + ⟪B(u, z), B(v, w)⟫ - ⟪B(u, w), B(v, z)⟫`. -/
theorem inner_curvatureTensor_eq_inner_curvatureTensor_add (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J 3 f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    (u v w z : TangentSpace I x) :
    inner ℝ (covM.curvatureTensor x u v w) z =
      inner ℝ (cov.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
          (mfderiv I J f x w)) (mfderiv I J f x z) +
        inner ℝ (immersionSecondFundamentalFormAt cov f x u z)
          (immersionSecondFundamentalFormAt cov f x v w) -
        inner ℝ (immersionSecondFundamentalFormAt cov f x u w)
          (immersionSecondFundamentalFormAt cov f x v z) := by
  have hf2 : ContMDiffAt I J 2 f x := (hf.contMDiffAt (hU.mem_nhds hxU)).of_le (by norm_num)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hd {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) : MDiffAt (T% V) x :=
    (hV x).mdifferentiableAt (by simp)
  rw [covM.curvatureTensor_apply x hX hY hZ,
    immersionSecondFundamentalFormAt_apply hf2 (hd hX) (hd hW),
    immersionSecondFundamentalFormAt_apply hf2 (hd hY) (hd hZ),
    immersionSecondFundamentalFormAt_apply hf2 (hd hX) (hd hZ),
    immersionSecondFundamentalFormAt_apply hf2 (hd hY) (hd hW)]
  exact inner_curvatureOperator_eq_inner_curvatureTensor_add h hcov ht hU hxU hf hg
    hX.contMDiffOn hY.contMDiffOn hZ.contMDiffOn (hd hW)

/-- **The Codazzi equation.** Let `f : M → N` be a map which is `C³` and whose differential
preserves inner products on an open set `U ∋ x`, `∇^M` the Levi-Civita connection of `M` and `∇^N`
a smooth metric-compatible torsion-free connection on `N`. Write
`(∇^⊥_X B)(Y, Z) = ∇^⊥_X (B(Y, Z)) - B(∇^M_X Y, Z) - B(Y, ∇^M_X Z)`, where the normal
covariant derivative `∇^⊥` is `TauCeti.immersionNormalConnection`. For vector fields `X, Y, Z` on
`M` which are smooth on `U` and a normal vector `ξ` at `x`,
`⟪R^N(df X, df Y) df Z, ξ⟫ = ⟪(∇^⊥_X B)(Y, Z) - (∇^⊥_Y B)(X, Z), ξ⟫`: the normal part of
`R^N(df X, df Y) df Z` is `(∇^⊥_X B)(Y, Z) - (∇^⊥_Y B)(X, Z)`. -/
theorem inner_curvatureTensor_eq_inner_codazzi (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J 3 f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    (hZ : CMDiff[U] ∞ (T% Z)) {ξ : TangentSpace J (f x)}
    (hξ : ξ ∈ orthogonalNormalSpace I J f x) :
    inner ℝ (cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x))
        (mfderiv I J f x (Z x))) ξ =
      inner ℝ ((immersionNormalConnection cov f (fun y ↦ immersionSecondFundamentalForm cov f Y Z y)
            X x - immersionSecondFundamentalForm cov f (fun y ↦ covM Y y (X y)) Z x -
            immersionSecondFundamentalForm cov f Y (fun y ↦ covM Z y (X y)) x) -
          (immersionNormalConnection cov f (fun y ↦ immersionSecondFundamentalForm cov f X Z y)
            Y x - immersionSecondFundamentalForm cov f (fun y ↦ covM X y (Y y)) Z x -
            immersionSecondFundamentalForm cov f X (fun y ↦ covM Z y (Y y)) x)) ξ := by
  have hd {V : Π y : M, TangentSpace I y} (hV : CMDiff[U] ∞ (T% V)) : MDiffAt (T% V) x :=
    mdifferentiableAt_of_contMDiffOn hU hxU hV
  have hT := contMDiffAt_mfderiv_apply hU hxU hf hZ
  have htM : covM.IsTorsionFree := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero covM).2
    h.torsion
  have htor := (CovariantDerivative.isTorsionFree_iff covM).1 htM (hd hX) (hd hY)
  rw [← cov.alongMap_alongMap_sub_alongMap_alongMap hT (hd hX) (hd hY),
    (alongMap_alongMap_mfderiv_eq_add (X := X) h hcov ht hU hxU hf hg hY hZ).2,
    (alongMap_alongMap_mfderiv_eq_add (X := Y) h hcov ht hU hxU hf hg hX hZ).2]
  simp only [inner_sub_left, inner_add_left]
  -- Every second fundamental form term pairs with `ξ` as the matching derivative of `df Z`.
  rw [← inner_immersionNormalConnection_of_mem (fun y ↦ immersionSecondFundamentalForm cov f Y Z y)
      X hξ,
    ← inner_immersionNormalConnection_of_mem (fun y ↦ immersionSecondFundamentalForm cov f X Z y)
      Y hξ,
    inner_immersionSecondFundamentalForm_of_mem (fun y ↦ covM Y y (X y)) Z hξ,
    inner_immersionSecondFundamentalForm_of_mem (fun y ↦ covM X y (Y y)) Z hξ,
    inner_immersionSecondFundamentalForm_of_mem Y (fun y ↦ covM Z y (X y)) hξ,
    inner_immersionSecondFundamentalForm_of_mem X (fun y ↦ covM Z y (Y y)) hξ]
  rw [← htor, map_sub, inner_sub_left]
  ring

/-- **The sectional curvatures of an isometric immersion.** Under the hypotheses of the Gauss
equation, the sectional curvature of `M` on `u, v` is that of `N` on `df u, df v` plus
`(⟪B(u, u), B(v, v)⟫ - ‖B(u, v)‖²) / det Gram(u, v)`. For a flat ambient this expresses the
intrinsic curvature through the second fundamental form alone. -/
theorem sectionalCurvature_eq_sectionalCurvature_add
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y)]
    (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J 3 f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    (u v : TangentSpace I x) :
    covM.sectionalCurvature h.isMetricCompatible x u v =
      cov.sectionalCurvature hcov (f x) (mfderiv I J f x u) (mfderiv I J f x v) +
        (inner ℝ (immersionSecondFundamentalFormAt cov f x u u)
            (immersionSecondFundamentalFormAt cov f x v v) -
          ‖immersionSecondFundamentalFormAt cov f x u v‖ ^ 2) /
          (Matrix.gram ℝ ![u, v]).det := by
  have hgram : Matrix.gram ℝ ![mfderiv I J f x u, mfderiv I J f x v] = Matrix.gram ℝ ![u, v] := by
    ext i j
    rw [Matrix.gram_apply, Matrix.gram_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hg x hxU]
  rw [CovariantDerivative.sectionalCurvature_apply, CovariantDerivative.sectionalCurvature_apply,
    hgram, inner_curvatureTensor_eq_inner_curvatureTensor_add h hcov ht hU hxU hf hg u v v u,
    immersionSecondFundamentalFormAt_comm ht v u, real_inner_self_eq_norm_sq, add_sub_assoc,
    add_div]

end TauCeti
