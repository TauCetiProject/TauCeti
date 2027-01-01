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
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Gauss
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Riemannian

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

Both are the positive-definite cases of the equations for a nondegenerate metric of any signature,
`IsLeviCivitaConnection.apply_curvatureTensor_eq_apply_curvatureTensor_mfderiv_add` and
`IsLeviCivitaConnection.normalPart_curvatureTensor_mfderiv` in the namespace
`TauCeti.Manifold.ContMDiffNondegenerateMetric`, where the proofs are. The Riemannian metrics of `M`
and `N` are nondegenerate metrics of class `C¹`, and the two second fundamental forms and normal
connections agree by
`TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Riemannian`. For a flat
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

omit [T2Space M] [CovariantDerivative.ContMDiffCovariantDerivative covM ∞] [T2Space N]
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] in
/-- The Riemannian metrics of `M` and `N` as nondegenerate metrics of class `C¹`: the given
connections are Levi-Civita connections of them, and the metric of `M` is induced by `f` near `x`
if `df` preserves inner products on a neighbourhood `U` of `x`. -/
private theorem exists_nondegenerateMetric (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : U ∈ 𝓝 x)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w)) :
    ∃ (gM : ContMDiffNondegenerateMetric (I := I) (M := M) 1)
      (gN : ContMDiffNondegenerateMetric (I := J) (M := N) 1),
      (∀ y (v w : TangentSpace I y), gM y v w = inner ℝ v w) ∧
      (∀ y (v w : TangentSpace J y), gN y v w = inner ℝ v w) ∧
      gM.IsLeviCivitaConnection covM ∧ gN.IsLeviCivitaConnection cov ∧
      ∀ᶠ y in 𝓝 x, gM y = gN.inducedFormL I f y := by
  let gM := (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := 1) (F := E)
    (V := fun y : M ↦ TangentSpace I y)).toNondegenerateMetric
  let gN := (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := J) (n := 1) (F := F)
    (V := fun y : N ↦ TangentSpace J y)).toNondegenerateMetric
  have hgM (y : M) (v w : TangentSpace I y) : gM y v w = inner ℝ v w :=
    (ContMDiffRiemannianMetric.toNondegenerateMetric_apply ..).trans
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner_eq_inner ..)
  have hgN (y : N) (v w : TangentSpace J y) : gN y v w = inner ℝ v w :=
    (ContMDiffRiemannianMetric.toNondegenerateMetric_apply ..).trans
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner_eq_inner ..)
  refine ⟨gM, gN, hgM, hgN,
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner hgM).2 h,
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner hgN).2
      ⟨hcov, (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).1 ht⟩, ?_⟩
  filter_upwards [hU] with y hy
  ext v w
  rw [hgM, ContMDiffNondegenerateMetric.inducedFormL_apply, hgN, hg y hy]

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
  have hx : U ∈ 𝓝 x := hU.mem_nhds hxU
  obtain ⟨gM, gN, hgM, hgN, hM, hN, hind⟩ := exists_nondegenerateMetric h hcov ht hx hg
  have hB := ContMDiffNondegenerateMetric.secondFundamentalForm_eq_immersionSecondFundamentalFormAt
    (cov := cov) (hgN (f x))
    (ContMDiffNondegenerateMetric.isInvertible_inducedFormL_of_apply_eq hind.self_of_nhds)
  simpa only [hgM, hgN, hB] using hM.apply_curvatureTensor_eq_apply_curvatureTensor_mfderiv_add hN
    one_ne_zero (hf.contMDiffAt hx) hind u v w z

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
  have hf2 : ContMDiffAt I J 2 f x := (hf.contMDiffAt (hU.mem_nhds hxU)).of_le (by norm_num)
  have hd {V : Π y : M, TangentSpace I y} (hV : CMDiff[U] ∞ (T% V)) : MDiffAt (T% V) x :=
    mdifferentiableAt_of_contMDiffOn hU hxU hV
  rw [← covM.curvatureTensor_apply_of_contMDiffOn x hU hxU hX hY hZ,
    inner_curvatureTensor_eq_inner_curvatureTensor_add h hcov ht hU hxU hf hg,
    immersionSecondFundamentalFormAt_apply hf2 (hd hX) hW,
    immersionSecondFundamentalFormAt_apply hf2 (hd hY) (hd hZ),
    immersionSecondFundamentalFormAt_apply hf2 (hd hX) (hd hZ),
    immersionSecondFundamentalFormAt_apply hf2 (hd hY) hW]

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
  have hx : U ∈ 𝓝 x := hU.mem_nhds hxU
  have hf3 := hf.contMDiffAt hx
  obtain ⟨gM, gN, -, hgN, hM, hN, hind⟩ := exists_nondegenerateMetric h hcov ht hx hg
  have hinv := hind.mono fun y hy ↦
    ContMDiffNondegenerateMetric.isInvertible_inducedFormL_of_apply_eq hy
  have hsm {V : Π y : M, TangentSpace I y} (hV : CMDiff[U] ∞ (T% V)) : CMDiffAt ∞ (T% V) x :=
    (hV x hxU).contMDiffAt hx
  -- The two second fundamental forms agree on vector fields, at `x` and near it.
  have hB {y : M} (hy : y ∈ U) (hyi : (gN.inducedFormL I f y).IsInvertible)
      (V : Π y : M, TangentSpace I y) {W : Π y : M, TangentSpace I y} (hW : CMDiff[U] ∞ (T% W)) :
      gN.secondFundamentalForm I cov f y (V y) (W y) = immersionSecondFundamentalForm cov f V W y :=
    ContMDiffNondegenerateMetric.secondFundamentalForm_apply_eq_immersionSecondFundamentalForm
      (hgN (f y)) ((hf.contMDiffAt (hU.mem_nhds hy)).of_le (by norm_num)) hyi V
      (mdifferentiableAt_of_contMDiffOn hU hy hW)
  have hD (V W : Π y : M, TangentSpace I y) :
      gN.normalConnection I cov f (fun y ↦ gN.secondFundamentalForm I cov f y (V y) (Z y)) x (W x) =
        immersionNormalConnection cov f (fun y ↦ immersionSecondFundamentalForm cov f V Z y)
          W x := by
    have hev : ∀ᶠ y in 𝓝 x, gN.secondFundamentalForm I cov f y (V y) (Z y) =
        immersionSecondFundamentalForm cov f V Z y := by
      filter_upwards [hx, hinv] with y hy hyi using hB hy hyi V hZ
    rw [ContMDiffNondegenerateMetric.normalConnection_eq_immersionNormalConnection (hgN (f x))
      hinv.self_of_nhds, immersionNormalConnection_def, immersionNormalConnection_def,
      cov.alongMap_congr f _ hev]
  have hξ' : ξ ∈ gN.orthogonalNormalSpace I f x := by
    rwa [ContMDiffNondegenerateMetric.orthogonalNormalSpace_eq_orthogonalNormalSpace (hgN (f x))]
  rw [← hgN, ← ContMDiffNondegenerateMetric.apply_normalPart_of_mem hξ',
    hM.normalPart_curvatureTensor_mfderiv hN one_ne_zero hf3 hind ((hsm hX).of_le (by simp))
      ((hsm hY).of_le (by simp)) ((hsm hZ).of_le (by simp)), hgN, hD Y X, hD X Y,
    hB hxU hinv.self_of_nhds (fun y ↦ covM Y y (X y)) hZ,
    hB hxU hinv.self_of_nhds (fun y ↦ covM X y (Y y)) hZ,
    hB hxU hinv.self_of_nhds Y (covM.contMDiffOn_apply hU hX (by simpa using hZ)),
    hB hxU hinv.self_of_nhds X (covM.contMDiffOn_apply hU hY (by simpa using hZ))]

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
