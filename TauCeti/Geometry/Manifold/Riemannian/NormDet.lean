/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Analysis.InnerProductSpace.Gram.NormDet
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Manifold
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Continuity of the norm determinant of a differential

Let `f : M → N` be a map between manifolds whose tangent spaces carry continuous Riemannian metrics.
The norm determinant `(mfderiv I J f x).toLinearMap.normDet` is the factor by which the differential
of `f` at `x` multiplies volumes of the dimension of `M`. It depends continuously on `x` where `f`
is `C¹`, because it is the metric Jacobian `Bundle.ContMDiffRiemannianMetric.jacobian` of `f`: on a
basis `e` of `T_xM`, its square is the quotient of the Gram determinant of `df (e i)` by that of
`e i`. The dimensions of `M` and `N` may differ, and no orientation is used.

## Main results

* `ContMDiffAt.continuousAt_normDet_mfderiv`, `ContMDiff.continuous_normDet_mfderiv`: continuity of
  the norm determinant of the differential of a `C¹` map, at a point and globally.
* `ContMDiffOn.continuousOn_normDet_mfderivWithin`: continuity of the within-set norm
  determinant on a set of unique differentiability.
-/

public section

open Bundle
open scoped Manifold Topology

/-- The norm determinant of the within-set differential of a `C¹` map is continuous on a
set of unique differentiability. -/
theorem ContMDiffOn.continuousOn_normDet_mfderivWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : V → M} {s : Set V} (hf : ContMDiffOn 𝓘(ℝ, V) I 1 f s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (fun x ↦ LinearMap.normDet (U := V)
      (mfderivWithin 𝓘(ℝ, V) I f s x).toLinearMap) s := by
  let b := stdOrthonormalBasis ℝ V
  have hsection (v : V) :
      ContinuousOn (fun x : V ↦ TotalSpace.mk' E (f x)
        (mfderivWithin 𝓘(ℝ, V) I f s x v)) s :=
    (hf.contMDiffOn_totalSpaceMk_mfderivWithin_apply (m := 0) (by simp) hs v).continuousOn
  have hgram : ContinuousOn
      (fun x : V ↦ Matrix.gram ℝ (fun i ↦ mfderivWithin 𝓘(ℝ, V) I f s x (b i))) s :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      simpa only [Matrix.gram_apply] using (hsection (b i)).inner_bundle (hsection (b j))
  refine (Real.continuous_sqrt.comp_continuousOn
    (continuous_id.matrix_det.comp_continuousOn hgram)).congr fun x _ ↦ ?_
  exact LinearMap.normDet_eq_sqrt_det_gram (U := V)
    (mfderivWithin 𝓘(ℝ, V) I f s x).toLinearMap b

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  {f : M → N}

/-- The norm determinant of the differential of `f` is continuous at each point where `f` is
`C¹`. -/
theorem ContMDiffAt.continuousAt_normDet_mfderiv {x₀ : M} (hf : ContMDiffAt I J 1 f x₀) :
    ContinuousAt (fun x ↦ (mfderiv I J f x).toLinearMap.normDet) x₀ := by
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have : IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let g := ContMDiffRiemannianMetric.ofInnerProductSpace I 0 E (fun x : M ↦ TangentSpace I x)
  let h := ContMDiffRiemannianMetric.ofInnerProductSpace J 0 F (fun y : N ↦ TangentSpace J y)
  refine (g.continuousAt_jacobian h f hf).congr (.of_forall fun x ↦ ?_)
  -- In a basis of `T_xM`, both sides are the square root of the ratio of Gram determinants.
  let b := Module.finBasis ℝ (TangentSpace I x)
  have hdet := (mfderiv I J f x).toLinearMap.det_gram_comp_eq_normDet_sq_mul b
    (Fintype.card_fin _).symm
  have hpos : 0 < (Matrix.gram ℝ b).det := (Matrix.posDef_gram_of_linearIndependent
    b.linearIndependent).det_pos
  have hsource : (Matrix.of fun i j ↦ g.inner x (b i) (b j)) = Matrix.gram ℝ b := by
    ext i j
    rw [Matrix.of_apply, ContMDiffRiemannianMetric.ofInnerProductSpace_inner, Matrix.gram_apply]
  have htarget : (Matrix.of fun i j ↦
      h.inner (f x) (mfderiv I J f x (b i)) (mfderiv I J f x (b j))) =
        Matrix.gram ℝ ((mfderiv I J f x).toLinearMap ∘ b) := by
    ext i j
    rw [Matrix.of_apply, ContMDiffRiemannianMetric.ofInnerProductSpace_inner, Matrix.gram_apply,
      Function.comp_apply, Function.comp_apply, ContinuousLinearMap.coe_coe]
  rw [g.jacobian_eq_sqrt_det_div h f b, hsource, htarget, hdet, RCLike.ofReal_real_eq_id, id_eq,
    mul_div_cancel_right₀ _ hpos.ne', Real.sqrt_sq (LinearMap.normDet_nonneg _)]

/-- The norm determinant of the differential of a `C¹` map is continuous. -/
theorem ContMDiff.continuous_normDet_mfderiv (hf : ContMDiff I J 1 f) :
    Continuous fun x ↦ (mfderiv I J f x).toLinearMap.normDet :=
  continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt_normDet_mfderiv
