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
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Gauss equation for an isometric immersion into a Riemannian manifold

Let `f : M → N` be a smooth isometric immersion of Riemannian manifolds, `∇^M` the Levi-Civita
connection of `M`, `∇^N` a smooth metric-compatible torsion-free connection on `TN` (the
Levi-Civita connection of `N`), and `B` the second fundamental form of `f`
(`TauCeti.immersionSecondFundamentalFormAt`). The **Gauss equation** compares the curvature
tensors `R^M` and `R^N`: for tangent vectors `u, v, w, z` at `x`,

`⟪R^M(u, v) w, z⟫ = ⟪R^N(df u, df v) df w, df z⟫ + ⟪B(u, z), B(v, w)⟫ - ⟪B(u, w), B(v, z)⟫`

(`TauCeti.inner_curvatureTensor_eq_inner_curvatureTensor_add`), with Lee's sign convention
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z` for both curvature tensors.

The proof applies the commutator identity for covariant differentiation along `f`
(`CovariantDerivative.alongMap_alongMap_sub_alongMap_alongMap`) to the field `df Z`, and expands
`∇^N_Y (df Z) = df (∇^M_Y Z) + B(Y, Z)` by the Gauss formula
(`TauCeti.alongMap_mfderiv_eq_mfderiv_add_immersionSecondFundamentalForm`). Pairing with `df W`,
the tangential terms give `R^M` by the induced Levi-Civita identity
(`CovariantDerivative.IsLeviCivitaConnection.inner_apply_eq_inner_alongMap`), and the normal terms
give `-⟪B(Y, Z), B(X, W)⟫` by metric compatibility along `f`, since `B(Y, Z)` is orthogonal to
`df W`. For a flat ambient inner product space the same identity is
`TauCeti.inner_curvatureTensor_eq_secondFundamentalForm`.

## Main results

* `TauCeti.inner_curvatureOperator_eq_inner_curvatureTensor_add`: the Gauss equation for smooth
  vector fields.
* `TauCeti.inner_curvatureTensor_eq_inner_curvatureTensor_add`: the pointwise Gauss equation.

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

section Regularity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- For a map `f` which is `C^(n + 1)` at `x` and a vector field `Y` which is `C^n` at `x`, the
tangent field `df Y` along `f` is `C^n` at `x` as a map into the tangent bundle of `N`. -/
theorem contMDiffAt_mfderiv_apply_totalSpace [IsManifold I 1 M] [IsManifold J ∞ N]
    {n : ℕ∞ω} [ENat.LEInfty n] {f : M → N} {x : M} (hf : ContMDiffAt I J (n + 1) f x)
    {Y : Π y : M, TangentSpace I y}
    (hY : ContMDiffAt I I.tangent n (fun y ↦ (Y y : TangentBundle I M)) x) :
    ContMDiffAt I J.tangent n (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Y y))) x := by
  have : IsManifold J (n + 1) N := .of_le (n := ∞) (by
    rw [show (∞ : ℕ∞ω) = ∞ + 1 by simp]
    gcongr
    exact ENat.LEInfty.out)
  have : ContMDiffVectorBundle n F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have he : f x ∈ (trivializationAt F (TangentSpace J) (f x)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hf1 : ContMDiffAt I J 1 f x := hf.of_le le_add_self
  have hφ : ContMDiffAt I 𝓘(ℝ, F) (n + 1) (extChartAt J (f x) ∘ f) x :=
    contMDiffAt_extChartAt.comp x hf
  have hd := (hφ.contMDiffAt_mvfderiv_apply (p := (Y x : TangentBundle I M)) le_rfl).comp x hY
  refine ContMDiffWithinAt.contMDiffAt (s := Set.univ) ?_ Filter.univ_mem
  refine (contMDiffWithinAt_sectionCoord_iff f _
    (hf.of_le le_self_add).contMDiffWithinAt he).1 ?_
  exact (hd.congr_of_eventuallyEq (sectionCoord_mfderiv_eventuallyEq hf1 Y)).contMDiffWithinAt

end Regularity

section Gauss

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
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {f : M → N}

omit [T2Space M] [CovariantDerivative.ContMDiffCovariantDerivative covM ∞] [T2Space N]
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] in
/-- The Gauss formula `∇^N_Y (df Z) = df (∇^M_Y Z) + B(Y, Z)` as an identity of fields along `f`,
for an isometric immersion and smooth fields. -/
private theorem alongMap_mfderiv_eq_fun_add (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiff I J ∞ f)
    (hg : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) =
      (fun y ↦ mfderiv I J f y (covM Z y (Y y))) +
        fun y ↦ immersionSecondFundamentalForm cov f Y Z y := by
  funext y
  exact alongMap_mfderiv_eq_mfderiv_add_immersionSecondFundamentalForm h hcov ht
    ((hf y).of_le (by simp)) (Filter.Eventually.of_forall hg) ((hY y).mdifferentiableAt (by simp))
    ((hZ y).mdifferentiableAt (by simp))

omit [T2Space M] in
/-- For an isometric immersion and smooth fields, the second fundamental form `B(Y, Z)` and the
image `df (∇^M_Y Z)` have differentiable readings in the chart at `f x`, and
`∇^N_X ∇^N_Y (df Z) = ∇^N_X (df (∇^M_Y Z)) + ∇^N_X B(Y, Z)` at `x`. -/
private theorem alongMap_alongMap_mfderiv_eq_add (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiff I J ∞ f)
    (hg : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f
      (fun y ↦ immersionSecondFundamentalForm cov f Y Z y) (f x)) x ∧
    cov.alongMap I f
        (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) x (X x) =
      cov.alongMap I f (fun y ↦ mfderiv I J f y (covM Z y (Y y))) x (X x) +
        cov.alongMap I f (fun y ↦ immersionSecondFundamentalForm cov f Y Z y) x (X x) := by
  have hYZ : CMDiff ∞ (T% fun y ↦ covM Z y (Y y)) :=
    covM.contMDiff_apply hY (by simpa using hZ)
  have he : f x ∈ (trivializationAt F (TangentSpace J) (f x)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hGF := alongMap_mfderiv_eq_fun_add h hcov ht hf hg hY hZ
  have hT : ContMDiffAt I J.tangent ∞
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Z y))) x :=
    contMDiffAt_mfderiv_apply_totalSpace (by simpa using hf x) (hZ x)
  have hDYT : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f
      (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) (f x)) x :=
    mdifferentiableAt_sectionCoord f _
      ((cov.contMDiffAt_alongMap_apply (n := ∞) (by simpa using hT) (hY x)).mdifferentiableAt
        (by simp)) he
  have hdYZ := mdifferentiableAt_sectionCoord_mfderiv ((hf x).of_le (by simp))
    ((hYZ x).mdifferentiableAt (by simp))
  have hB : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f
      (fun y ↦ immersionSecondFundamentalForm cov f Y Z y) (f x)) x := by
    have heq : (fun y ↦ immersionSecondFundamentalForm cov f Y Z y) =
        (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) -
          fun y ↦ mfderiv I J f y (covM Z y (Y y)) := by
      rw [hGF]
      abel
    rw [heq, sectionCoord_sub]
    exact hDYT.sub hdYZ
  refine ⟨hB, ?_⟩
  rw [hGF, cov.alongMap_add f _ _ hdYZ hB, add_apply]

omit [T2Space M] in
/-- **The covariant derivative of the Gauss formula, paired with `df W`.** For an isometric
immersion and smooth fields, `⟪∇^N_X ∇^N_Y (df Z), df W⟫ = ⟪∇^M_X ∇^M_Y Z, W⟫ - ⟪B(Y, Z), B(X, W)⟫`
at `x`. -/
private theorem inner_alongMap_alongMap_mfderiv (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiff I J ∞ f)
    (hg : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y Z W : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) (x : M) :
    inner ℝ (cov.alongMap I f
        (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) x (X x))
        (mfderiv I J f x (W x)) =
      inner ℝ (covM (fun y ↦ covM Z y (Y y)) x (X x)) (W x) -
        inner ℝ (immersionSecondFundamentalForm cov f Y Z x)
          (immersionSecondFundamentalForm cov f X W x) := by
  have hf2 : ContMDiffAt I J 2 f x := (hf x).of_le (by simp)
  have hg' : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w) :=
    Filter.Eventually.of_forall hg
  have hd {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) : MDiffAt (T% U) x :=
    (hU x).mdifferentiableAt (by simp)
  have hYZ : CMDiff ∞ (T% fun y ↦ covM Z y (Y y)) :=
    covM.contMDiff_apply hY (by simpa using hZ)
  obtain ⟨hB, hsplit⟩ := alongMap_alongMap_mfderiv_eq_add (X := X) h hcov ht hf hg hY hZ x
  rw [hsplit, inner_add_left,
    ← h.inner_apply_eq_inner_alongMap hcov ht hf2 hg' (hd hX) (hd hYZ) (W x)]
  -- The normal term, by metric compatibility along `f`.
  have h0 : (fun y ↦ inner ℝ (immersionSecondFundamentalForm cov f Y Z y)
      (mfderiv I J f y (W y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦
      inner_coe_orthogonalNormalSpace_mfderiv ⟨_, immersionSecondFundamentalForm_mem Y Z y⟩ (W y)
  have hm := hcov.mvfderiv_inner_alongMap (hf2.mdifferentiableAt (by simp)) hB
    (mdifferentiableAt_sectionCoord_mfderiv hf2 (hd hW)) (X x)
  rw [h0, mvfderiv_const, zero_apply,
    alongMap_mfderiv_eq_mfderiv_add_immersionSecondFundamentalForm h hcov ht hf2 hg'
      (hd hX) (hd hW), inner_add_right,
    inner_coe_orthogonalNormalSpace_mfderiv ⟨_, immersionSecondFundamentalForm_mem Y Z x⟩] at hm
  linarith

omit [T2Space M] in
/-- **The Gauss equation for vector fields.** Let `f : M → N` be a smooth map whose differential
preserves inner products, `∇^M` the Levi-Civita connection of `M` and `∇^N` a smooth
metric-compatible torsion-free connection on `N`. For smooth vector fields `X, Y, Z, W` on `M`,
at every point,
`⟪R^M(X, Y) Z, W⟫ = ⟪R^N(df X, df Y) df Z, df W⟫ + ⟪B(X, W), B(Y, Z)⟫ - ⟪B(X, Z), B(Y, W)⟫`. -/
theorem inner_curvatureOperator_eq_inner_curvatureTensor_add (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiff I J ∞ f)
    (hg : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y Z W : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) (x : M) :
    inner ℝ (covM.curvatureOperator X Y Z x) (W x) =
      inner ℝ (cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x))
          (mfderiv I J f x (Z x))) (mfderiv I J f x (W x)) +
        inner ℝ (immersionSecondFundamentalForm cov f X W x)
          (immersionSecondFundamentalForm cov f Y Z x) -
        inner ℝ (immersionSecondFundamentalForm cov f X Z x)
          (immersionSecondFundamentalForm cov f Y W x) := by
  have hf2 : ContMDiffAt I J 2 f x := (hf x).of_le (by simp)
  have hd {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) : MDiffAt (T% U) x :=
    (hU x).mdifferentiableAt (by simp)
  have hT : ContMDiffAt I J.tangent 2
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Z y))) x :=
    contMDiffAt_mfderiv_apply_totalSpace ((hf x).of_le (by simp)) ((hZ x).of_le (by simp))
  -- The bracket direction, extended to a field.
  let U : Π y : M, TangentSpace I y := extend E (mlieBracket I X Y x)
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E _
  have hUx : U x = mlieBracket I X Y x := by simp [U]
  have h3 := h.inner_apply_eq_inner_alongMap hcov ht hf2 (Filter.Eventually.of_forall hg) hU
    (hd hZ) (W x)
  rw [hUx] at h3
  rw [← cov.alongMap_alongMap_sub_alongMap_alongMap hT (hd hX) (hd hY), inner_sub_left,
    inner_sub_left, inner_alongMap_alongMap_mfderiv h hcov ht hf hg hX hY hZ hW,
    inner_alongMap_alongMap_mfderiv h hcov ht hf hg hY hX hZ hW, ← h3,
    CovariantDerivative.curvatureOperator_apply, inner_sub_left, inner_sub_left,
    real_inner_comm (immersionSecondFundamentalForm cov f X W x)]
  ring

/-- **The Gauss equation.** Let `f : M → N` be a smooth map whose differential preserves inner
products, `∇^M` the Levi-Civita connection of `M` and `∇^N` a smooth metric-compatible
torsion-free connection on `N`, with second fundamental form `B`. For tangent vectors
`u, v, w, z` at `x`,
`⟪R^M(u, v) w, z⟫ = ⟪R^N(df u, df v) df w, df z⟫ + ⟪B(u, z), B(v, w)⟫ - ⟪B(u, w), B(v, z)⟫`. -/
theorem inner_curvatureTensor_eq_inner_curvatureTensor_add (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiff I J ∞ f)
    (hg : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    (x : M) (u v w z : TangentSpace I x) :
    inner ℝ (covM.curvatureTensor x u v w) z =
      inner ℝ (cov.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
          (mfderiv I J f x w)) (mfderiv I J f x z) +
        inner ℝ (immersionSecondFundamentalFormAt cov f x u z)
          (immersionSecondFundamentalFormAt cov f x v w) -
        inner ℝ (immersionSecondFundamentalFormAt cov f x u w)
          (immersionSecondFundamentalFormAt cov f x v z) := by
  have hf2 : ContMDiffAt I J 2 f x := (hf x).of_le (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hd {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) : MDiffAt (T% U) x :=
    (hU x).mdifferentiableAt (by simp)
  rw [covM.curvatureTensor_apply x hX hY hZ,
    immersionSecondFundamentalFormAt_apply hf2 (hd hX) (hd hW),
    immersionSecondFundamentalFormAt_apply hf2 (hd hY) (hd hZ),
    immersionSecondFundamentalFormAt_apply hf2 (hd hX) (hd hZ),
    immersionSecondFundamentalFormAt_apply hf2 (hd hY) (hd hW)]
  exact inner_curvatureOperator_eq_inner_curvatureTensor_add h hcov ht hf hg hX hY hZ hW x

omit [T2Space M] in
/-- **The Codazzi equation.** Let `f : M → N` be a smooth map whose differential preserves inner
products, `∇^M` the Levi-Civita connection of `M` and `∇^N` a smooth metric-compatible
torsion-free connection on `N`. Write
`(∇^⊥_X B)(Y, Z) = ∇^⊥_X (B(Y, Z)) - B(∇^M_X Y, Z) - B(Y, ∇^M_X Z)`, where the normal
covariant derivative `∇^⊥` is `TauCeti.immersionNormalConnection`. For smooth vector fields
`X, Y, Z` on `M` and a normal vector `ξ` at `x`,
`⟪R^N(df X, df Y) df Z, ξ⟫ = ⟪(∇^⊥_X B)(Y, Z) - (∇^⊥_Y B)(X, Z), ξ⟫`: the normal part of
`R^N(df X, df Y) df Z` is `(∇^⊥_X B)(Y, Z) - (∇^⊥_Y B)(X, Z)`. -/
theorem inner_curvatureTensor_eq_inner_codazzi (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiff I J ∞ f)
    (hg : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) {x : M} {ξ : TangentSpace J (f x)}
    (hξ : ξ ∈ orthogonalNormalSpace I J f x) :
    inner ℝ (cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x))
        (mfderiv I J f x (Z x))) ξ =
      inner ℝ ((immersionNormalConnection cov f (fun y ↦ immersionSecondFundamentalForm cov f Y Z y)
            X x - immersionSecondFundamentalForm cov f (fun y ↦ covM Y y (X y)) Z x -
            immersionSecondFundamentalForm cov f Y (fun y ↦ covM Z y (X y)) x) -
          (immersionNormalConnection cov f (fun y ↦ immersionSecondFundamentalForm cov f X Z y)
            Y x - immersionSecondFundamentalForm cov f (fun y ↦ covM X y (Y y)) Z x -
            immersionSecondFundamentalForm cov f X (fun y ↦ covM Z y (Y y)) x)) ξ := by
  have hf2 : ContMDiffAt I J 2 f x := (hf x).of_le (by simp)
  have hg' : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w) :=
    Filter.Eventually.of_forall hg
  have hd {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) : MDiffAt (T% U) x :=
    (hU x).mdifferentiableAt (by simp)
  have hT : ContMDiffAt I J.tangent 2
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Z y))) x :=
    contMDiffAt_mfderiv_apply_totalSpace ((hf x).of_le (by simp)) ((hZ x).of_le (by simp))
  -- The normal part of `∇^N_U (df V)` is `B(U, V)`.
  have hnormal {U V : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x)
      (hV : MDiffAt (T% V) x) :
      inner ℝ (cov.alongMap I f (fun y ↦ mfderiv I J f y (V y)) x (U x)) ξ =
        inner ℝ (immersionSecondFundamentalForm cov f U V x) ξ := by
    rw [alongMap_mfderiv_eq_mfderiv_add_immersionSecondFundamentalForm h hcov ht hf2 hg' hU hV,
      inner_add_left, inner_mfderiv_coe_orthogonalNormalSpace _ ⟨ξ, hξ⟩, zero_add]
  -- `B(U, Z)` at `x` depends on `U` only through `U x`.
  have hBval {U : Π y : M, TangentSpace I y} :
      inner ℝ (immersionSecondFundamentalForm cov f U Z x) ξ =
        inner ℝ (cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) x (U x)) ξ :=
    inner_immersionSecondFundamentalForm_of_mem U Z hξ
  have hYZ : CMDiff ∞ (T% fun y ↦ covM Z y (Y y)) :=
    covM.contMDiff_apply hY (by simpa using hZ)
  have hXZ : CMDiff ∞ (T% fun y ↦ covM Z y (X y)) :=
    covM.contMDiff_apply hX (by simpa using hZ)
  have htM : covM.IsTorsionFree := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero covM).2
    h.torsion
  have htor := (CovariantDerivative.isTorsionFree_iff covM).1 htM (hd hX) (hd hY)
  rw [← cov.alongMap_alongMap_sub_alongMap_alongMap hT (hd hX) (hd hY),
    (alongMap_alongMap_mfderiv_eq_add (X := X) h hcov ht hf hg hY hZ x).2,
    (alongMap_alongMap_mfderiv_eq_add (X := Y) h hcov ht hf hg hX hZ x).2]
  simp only [inner_sub_left, inner_add_left]
  rw [hnormal (hd hX) (hd hYZ), hnormal (hd hY) (hd hXZ),
    ← inner_immersionNormalConnection_of_mem _ X hξ,
    ← inner_immersionNormalConnection_of_mem _ Y hξ,
    hBval (U := fun y ↦ covM Y y (X y)), hBval (U := fun y ↦ covM X y (Y y)),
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
    (ht : cov.IsTorsionFree) (hf : ContMDiff I J ∞ f)
    (hg : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    (x : M) (u v : TangentSpace I x) :
    covM.sectionalCurvature h.isMetricCompatible x u v =
      cov.sectionalCurvature hcov (f x) (mfderiv I J f x u) (mfderiv I J f x v) +
        (inner ℝ (immersionSecondFundamentalFormAt cov f x u u)
            (immersionSecondFundamentalFormAt cov f x v v) -
          ‖immersionSecondFundamentalFormAt cov f x u v‖ ^ 2) /
          (Matrix.gram ℝ ![u, v]).det := by
  have hgram : Matrix.gram ℝ ![mfderiv I J f x u, mfderiv I J f x v] = Matrix.gram ℝ ![u, v] := by
    ext i j
    fin_cases i <;> fin_cases j <;> exact (hg x _ _).symm
  rw [CovariantDerivative.sectionalCurvature_apply, CovariantDerivative.sectionalCurvature_apply,
    hgram, inner_curvatureTensor_eq_inner_curvatureTensor_add h hcov ht hf hg x u v v u,
    immersionSecondFundamentalFormAt_comm ht v u, real_inner_self_eq_norm_sq, add_sub_assoc,
    add_div]

end Gauss

end TauCeti
