/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.VectorSpace

/-!
# Full curvature norm of a Riemannian product

The product curvature norm is the square root of the sum of the squared factor norms.
A flat factor on either side leaves the other factor's curvature norm unchanged. The
standard real line is a flat factor, in particular on the right in the cylinder metric.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Manifold
open scoped ContDiff Manifold TauCeti

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContMDiffRiemannianBundle J ∞ F (TangentSpace J : N → Type _)]

/-- The squared full curvature norm of a product is the sum of the squared factor norms. -/
theorem riemannCurvatureNorm_sq_leviCivitaConnection_prod (p : M × N) :
    (leviCivitaConnection (I.prod J) (M × N)).riemannCurvatureNorm p ^ 2 =
      (leviCivitaConnection I M).riemannCurvatureNorm p.1 ^ 2 +
      (leviCivitaConnection J N).riemannCurvatureNorm p.2 ^ 2 := by
  let b₁ := stdOrthonormalBasis ℝ (TangentSpace I p.1)
  let b₂ := stdOrthonormalBasis ℝ (TangentSpace J p.2)
  let b := (b₁.prod b₂).map (tangentSpaceProdLinearIsometryEquiv p).symm
  rw [riemannCurvatureNorm_sq_eq_sum _ p b, riemannCurvatureNorm_sq_eq_sum _ p.1 b₁,
    riemannCurvatureNorm_sq_eq_sum _ p.2 b₂]
  simp only [Fintype.sum_sum_type, riemannCurvatureTensor_leviCivitaConnection_prod, b,
    OrthonormalBasis.map_apply, tangentSpaceProdLinearIsometryEquiv_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, OrthonormalBasis.prod_apply, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr, LinearMap.inl_apply, LinearMap.inr_apply, map_zero,
    LinearMap.zero_apply, add_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero]

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]

/-- The squared full curvature norm for the product of two supplied smooth metrics is the
sum of their squared full curvature norms. -/
theorem riemannCurvatureNorm_sq_prodTangentSpace
    (g₁ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)) (p : M × N) :
    (g₁.prodTangentSpace g₂).riemannCurvatureNorm p ^ 2 =
      g₁.riemannCurvatureNorm p.1 ^ 2 + g₂.riemannCurvatureNorm p.2 ^ 2 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g₂.toRiemannianMetric⟩
  have hg : (g₁.prodTangentSpace g₂).toRiemannianMetric = RiemannianBundle.g := by
    exact congrArg (fun b : RiemannianBundle (fun q : M × N ↦ TangentSpace (I.prod J) q) ↦ b.g)
      (g₁.prodTangentSpace_riemannianBundle_eq_instRiemannianBundleProd g₂)
  rw [(g₁.prodTangentSpace g₂).riemannCurvatureNorm_eq_of_toRiemannianMetric_eq hg p,
    TauCeti.Manifold.riemannCurvatureNorm_sq_leviCivitaConnection_prod, riemannCurvatureNorm_def,
    riemannCurvatureNorm_def]

/-- The full curvature norm of a product is the square root of the sum of the squares of
the full curvature norms of its factors. -/
theorem riemannCurvatureNorm_prodTangentSpace
    (g₁ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)) (p : M × N) :
    (g₁.prodTangentSpace g₂).riemannCurvatureNorm p =
      Real.sqrt (g₁.riemannCurvatureNorm p.1 ^ 2 + g₂.riemannCurvatureNorm p.2 ^ 2) := by
  rw [← riemannCurvatureNorm_sq_prodTangentSpace, Real.sqrt_sq
    ((g₁.prodTangentSpace g₂).riemannCurvatureNorm_nonneg p)]

/-- A left factor with zero full curvature leaves the curvature norm of the right factor
unchanged in the product. -/
theorem riemannCurvatureNorm_prodTangentSpace_of_left_eq_zero
    (g₁ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)) (p : M × N)
    (h : g₁.riemannCurvatureNorm p.1 = 0) :
    (g₁.prodTangentSpace g₂).riemannCurvatureNorm p = g₂.riemannCurvatureNorm p.2 := by
  rw [riemannCurvatureNorm_prodTangentSpace, h, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (g₂.riemannCurvatureNorm_nonneg p.2)]

/-- A right factor with zero full curvature leaves the curvature norm of the left factor
unchanged in the product. -/
theorem riemannCurvatureNorm_prodTangentSpace_of_right_eq_zero
    (g₁ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)) (p : M × N)
    (h : g₂.riemannCurvatureNorm p.2 = 0) :
    (g₁.prodTangentSpace g₂).riemannCurvatureNorm p = g₁.riemannCurvatureNorm p.1 := by
  rw [riemannCurvatureNorm_prodTangentSpace, h, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq (g₁.riemannCurvatureNorm_nonneg p.1)]

local notation "gℝ" => ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := (TangentSpace 𝓘(ℝ) : ℝ → Type _))

/-- Adding the standard real line in a cylinder preserves the full curvature norm. -/
@[simp]
theorem riemannCurvatureNorm_cylinder
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (p : M × ℝ) :
    g.cylinder.riemannCurvatureNorm p = g.riemannCurvatureNorm p.1 := by
  rw [cylinder_eq_prodTangentSpace]
  exact riemannCurvatureNorm_prodTangentSpace_of_right_eq_zero _ _ _
    (riemannCurvatureNorm_riemannianMetricVectorSpace p.2)

/-- The product with an open subset of the standard real line has the curvature norm of
the other factor. -/
@[simp]
theorem riemannCurvatureNorm_real_restrictOpenTangentSpace_prodTangentSpace
    (U : TopologicalSpace.Opens ℝ)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (p : U × M) :
    ((((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).restrictOpenTangentSpace
        U).prodTangentSpace g).riemannCurvatureNorm p =
      g.riemannCurvatureNorm p.2 := by
  apply riemannCurvatureNorm_prodTangentSpace_of_left_eq_zero
  rw [riemannCurvatureNorm_restrictOpenTangentSpace]
  exact riemannCurvatureNorm_riemannianMetricVectorSpace (p.1 : ℝ)

/-- Taking the product with the standard real line preserves the full curvature norm. -/
@[simp]
theorem riemannCurvatureNorm_real_prodTangentSpace
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (p : ℝ × M) :
    ((gℝ).prodTangentSpace g).riemannCurvatureNorm p = g.riemannCurvatureNorm p.2 := by
  apply riemannCurvatureNorm_prodTangentSpace_of_left_eq_zero
  exact (gℝ).riemannCurvatureNorm_eq_zero_of_toRiemannianMetric_eq
    toRiemannianMetric_ofIsContMDiffRiemannianBundle p.1

end Bundle.ContMDiffRiemannianMetric
