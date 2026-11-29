/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Comparison of Jacobians in a fixed Riemannian tangent norm

Near a chart center the metric at each point and the metric at the center distort coordinate
tangent vectors by an arbitrarily small multiplicative factor. This file compares the Riemannian
Jacobian to the Euclidean Jacobian computed in the tangent norm at the center.
-/

public section

open Bundle Filter Manifold Set
open scoped Bundle Manifold Topology

namespace TauCeti

variable {E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- In an orthonormal basis the Riemannian Jacobian is the norm determinant of the manifold
derivative. -/
theorem riemannianJacobian_eq_normDet_mfderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ F) (f : F → M) (x : F) :
    let D : F →L[ℝ] TangentSpace I (f x) := mfderiv% f x
    riemannianJacobian (I := I) b.toBasis f x = D.toLinearMap.normDet := by
  intro D
  have h := LinearMap.normDet_sq_eq_det_gram D.toLinearMap b
  simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] at h
  rw [riemannianJacobian_eq_sqrt_det_gram]
  -- The chart on a normed model identifies its tangent space with the model itself.
  change Real.sqrt (Matrix.gram ℝ (fun i ↦ D (b i))).det = D.toLinearMap.normDet
  rw [← h, Real.sqrt_sq (LinearMap.normDet_nonneg _)]

private theorem normDet_comp_le_of_norm_le {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (L : X →ₗ[ℝ] Y) (A : Y →L[ℝ] Z) {r : ℝ} (hA : ‖A‖ ≤ r) :
    (A.toLinearMap ∘ₗ L).normDet ≤ r ^ Module.finrank ℝ X * L.normDet := by
  rw [LinearMap.normDet_comp]
  by_cases hL : L.normDet = 0
  · simp [hL]
  have hd := (L.normDet_ne_zero_tfae.out 1 3).mp hL
  apply mul_le_mul_of_nonneg_right _ (LinearMap.normDet_nonneg _)
  rw [← hd]
  apply LinearMap.normDet_le_pow_finrank_of_norm_le _ fun v ↦ ?_
  exact (A.le_opNorm (v : Y)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

/-- The two Jacobians on a neighborhood of the chart center differ by at most the prescribed
factor to the power of the source dimension. The comparison holds for maps in arbitrary
codimension. -/
theorem exists_open_riemannianJacobian_le_mul_normDet_extChartAt_tangentSpace
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F)
    (p : M) {r : ℝ} (hr : 1 < r) :
    let A := (trivializationAt E (TangentSpace I) p).symmL ℝ p
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ (f : F → M) (x : F),
      ContinuousAt f x → f x ∈ U →
      let J := (fderiv ℝ (A ∘ extChartAt I p ∘ f) x).toLinearMap.normDet
      riemannianJacobian (I := I) b.toBasis f x ≤ r ^ Module.finrank ℝ F * J ∧
      J ≤ r ^ Module.finrank ℝ F * riemannianJacobian (I := I) b.toBasis f x := by
  intro A
  let T := trivializationAt E (TangentSpace I) p
  have hsrc : ∀ᶠ y in 𝓝 p, y ∈ (chartAt H p).source := chart_source_mem_nhds H p
  have hp := (hsrc.and
    (eventually_norm_symmL_trivializationAt_comp_self_lt E (TangentSpace I) p hr)).and
    (eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) p hr)
  obtain ⟨U, hU, hUopen, hpU⟩ := mem_nhds_iff.1 hp
  refine ⟨U, hUopen, hpU, fun f x hf hx ↦ ?_⟩
  have hxsrc : f x ∈ (chartAt H p).source := (hU hx).1.1
  have hbase : f x ∈ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet] using hxsrc
  let D : F →L[ℝ] TangentSpace I (f x) := mfderiv% f x
  let B := T.symmL ℝ (f x) ∘L T.continuousLinearMapAt ℝ p
  let C := A ∘L T.continuousLinearMapAt ℝ (f x)
  have hforward : fderiv ℝ (A ∘ extChartAt I p ∘ f) x = C ∘L D := by
    have hpbase : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
    let Aequiv := (T.continuousLinearEquivAt ℝ p hpbase).symm
    have hEq : A = Aequiv.toContinuousLinearMap := by
      exact (Trivialization.symm_continuousLinearEquivAt_eq' T hpbase).symm
    rw [hEq, ContinuousLinearEquiv.coe_coe, Aequiv.comp_fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, C, D]
    rw [hf.fderiv_extChartAt_comp_apply (by simpa only [extChartAt_source] using hxsrc),
      ← TangentBundle.continuousLinearMapAt_trivializationAt hxsrc]
    rw [hEq]
    rfl
  have hback : D = B ∘L fderiv ℝ (A ∘ extChartAt I p ∘ f) x := by
    rw [hforward]
    ext v
    simp only [B, C, ContinuousLinearMap.comp_apply]
    rw [Trivialization.continuousLinearMapAt_symmL _ (FiberBundle.mem_baseSet_trivializationAt' p)]
    exact (Trivialization.symmL_continuousLinearMapAt _ hbase _).symm
  dsimp only
  rw [riemannianJacobian_eq_normDet_mfderiv]
  change D.toLinearMap.normDet ≤
      r ^ Module.finrank ℝ F * (fderiv ℝ (A ∘ extChartAt I p ∘ f) x).toLinearMap.normDet ∧ _
  constructor
  · nth_rw 1 [hback]
    exact normDet_comp_le_of_norm_le _ B (hU hx).1.2.le
  · rw [hforward]
    exact normDet_comp_le_of_norm_le _ C (hU hx).2.le

end TauCeti
