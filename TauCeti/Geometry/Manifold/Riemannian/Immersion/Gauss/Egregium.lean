/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Symmetric.TwoDimensional
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Gauss.Manifold
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature

/-!
# Theorema Egregium for hypersurfaces

Let `f : M → N` be a map of Riemannian manifolds which is smooth and preserves inner products on
an open set `U ∋ x`, with second fundamental form `B` at `x`
(`TauCeti.immersionSecondFundamentalFormAt`), for the Levi-Civita connections of `M` and `N`.
Suppose that `f` has codimension one at `x`: the normal space `(range df_x)^⊥` is a line, spanned by
a unit vector `ν`. Then `B` is scalar, `B(u, w) = ⟪S_ν u, w⟫ ν`, where `S_ν` is the shape operator
of `f` at `x` in the direction `ν` (`TauCeti.immersionShapeOperatorAt`,
`TauCeti.immersionSecondFundamentalFormAt_eq_inner_smul`). Substituting this in the
sectional contraction of the Gauss equation
(`TauCeti.sectionalCurvature_eq_sectionalCurvature_add`) gives, for every hypersurface,

`sec^M(u, v) = sec^N(df u, df v) + (⟪S_ν u, u⟫ ⟪S_ν v, v⟫ - ⟪S_ν u, v⟫²) / det Gram(u, v)`

(`TauCeti.sectionalCurvature_eq_sectionalCurvature_add_shapeOperator`). For a surface, `dim M = 2`,
the numerator is `det S_ν · det Gram(u, v)` for every pair `u, v`
(`LinearMap.IsSymmetric.inner_mul_inner_sub_inner_sq_eq_det_mul_det_gram`), so the Gauss curvature
of `M` at `x` is the sectional curvature of `N` on the tangent plane plus `det S_ν`
(`TauCeti.sectionalCurvature_eq_sectionalCurvature_add_det`): **Theorema Egregium**. In a flat
ambient space the Gauss curvature is `det S_ν`, the product of the two principal curvatures, which
is a priori extrinsic but is determined by the metric of `M`. Reversing `ν` negates `S_ν` and
leaves `det S_ν` unchanged in even dimension (`TauCeti.det_immersionShapeOperatorAt_neg`), so the
statement does not depend on the choice of unit normal.

## Main results

* `TauCeti.sectionalCurvature_eq_sectionalCurvature_add_shapeOperator`: the sectional curvatures
  of a hypersurface through its shape operator.
* `TauCeti.sectionalCurvature_eq_sectionalCurvature_add_det`: Theorema Egregium for surfaces.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 8 (the Gauss equation for hypersurfaces and the Theorema Egregium), the convention
  reference of the RiemannianGeometry roadmap.
-/

public section

open Bundle Manifold Module
open scoped ContDiff InnerProductSpace Manifold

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

/-- **The Gauss equation for hypersurfaces.** Let `f : M → N` be a map which is smooth and whose
differential preserves inner products on an open set `U ∋ x`, `∇^M` the Levi-Civita connection of
`M` and `∇^N` a smooth metric-compatible torsion-free connection on `N`. If the normal space of `f`
at `x` is a line spanned by the unit vector `ν`, then the sectional curvature of `M` on `u, v` is
that of `N` on `df u, df v` plus `(⟪S_ν u, u⟫ ⟪S_ν v, v⟫ - ⟪S_ν u, v⟫²) / det Gram(u, v)`. -/
theorem sectionalCurvature_eq_sectionalCurvature_add_shapeOperator
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y)]
    (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J ∞ f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    (hline : finrank ℝ (orthogonalNormalSpace I J f x) = 1) {ν : TangentSpace J (f x)}
    (hν : ν ∈ orthogonalNormalSpace I J f x) (hν1 : ‖ν‖ = 1) (u v : TangentSpace I x) :
    covM.sectionalCurvature h.isMetricCompatible x u v =
      cov.sectionalCurvature hcov (f x) (mfderiv I J f x u) (mfderiv I J f x v) +
        (⟪immersionShapeOperatorAt cov f x ν u, u⟫_ℝ *
            ⟪immersionShapeOperatorAt cov f x ν v, v⟫_ℝ -
          ⟪immersionShapeOperatorAt cov f x ν u, v⟫_ℝ ^ 2) /
          (Matrix.gram ℝ ![u, v]).det := by
  rw [sectionalCurvature_eq_sectionalCurvature_add h hcov ht hU hxU hf hg u v]
  simp only [immersionSecondFundamentalFormAt_eq_inner_smul hline hν hν1, inner_smul_left,
    inner_smul_right, norm_smul, real_inner_self_eq_norm_sq, hν1, RCLike.conj_to_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **Theorema Egregium.** Let `f : M → N` be a map from a surface, `dim M = 2`, which is smooth and
whose differential preserves inner products on an open set `U ∋ x`, `∇^M` the Levi-Civita
connection of `M` and `∇^N` a smooth metric-compatible torsion-free connection on `N`. If the normal
space of `f` at `x` is a line spanned by the unit vector `ν`, then for linearly independent
`u, v` the sectional (Gauss) curvature of `M` at `x` is the sectional curvature of `N` on
`df u, df v` plus the determinant of the shape operator `S_ν`. -/
theorem sectionalCurvature_eq_sectionalCurvature_add_det
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y)]
    (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J ∞ f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    (hE : finrank ℝ E = 2) (hline : finrank ℝ (orthogonalNormalSpace I J f x) = 1)
    {ν : TangentSpace J (f x)} (hν : ν ∈ orthogonalNormalSpace I J f x) (hν1 : ‖ν‖ = 1)
    {u v : TangentSpace I x} (huv : LinearIndependent ℝ ![u, v]) :
    covM.sectionalCurvature h.isMetricCompatible x u v =
      cov.sectionalCurvature hcov (f x) (mfderiv I J f x u) (mfderiv I J f x v) +
        LinearMap.det (immersionShapeOperatorAt (I := I) cov f x ν) := by
  rw [sectionalCurvature_eq_sectionalCurvature_add_shapeOperator h hcov ht hU hxU hf hg hline hν
      hν1 u v,
    (isSymmetric_immersionShapeOperatorAt ht ν).inner_mul_inner_sub_inner_sq_eq_det_mul_det_gram
      hE u v,
    mul_div_assoc, div_self (Matrix.det_gram_ne_zero_iff_linearIndependent.2 huv), mul_one]

end TauCeti
