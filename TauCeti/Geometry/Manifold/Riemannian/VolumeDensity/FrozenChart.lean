/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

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

/-- The two Jacobians on a neighborhood of the chart center differ by at most the prescribed
factor to the power of the source dimension. The comparison holds for maps in arbitrary
codimension. -/
theorem
    _root_.OrthonormalBasis.exists_open_riemannianJacobian_le_mul_normDet_extChartAt_tangentSpace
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
  let D : F →L[ℝ] TangentSpace I (f x) := mfderiv% f x
  let B := T.symmL ℝ (f x) ∘L T.continuousLinearMapAt ℝ p
  let C := A ∘L T.continuousLinearMapAt ℝ (f x)
  have hpbase : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let Aequiv := (T.continuousLinearEquivAt ℝ p hpbase).symm
  have hEq : A = Aequiv.toContinuousLinearMap :=
    (Trivialization.symm_continuousLinearEquivAt_eq' T hpbase).symm
  have hz : f x ∈ (extChartAt I p).source := by simpa only [extChartAt_source] using hxsrc
  have hfrozen : fderiv ℝ (A ∘ extChartAt I p ∘ f) x =
      A ∘L fderiv ℝ (extChartAt I p ∘ f) x := by
    rw [hEq, ContinuousLinearEquiv.coe_coe, Aequiv.comp_fderiv]
  have hforward : fderiv ℝ (A ∘ extChartAt I p ∘ f) x = C ∘L D := by
    rw [hfrozen]
    ext v
    simp only [ContinuousLinearMap.comp_apply, C, D]
    rw [hf.fderiv_extChartAt_comp_apply hz,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hxsrc]
    rfl
  have hback : D = B ∘L fderiv ℝ (A ∘ extChartAt I p ∘ f) x := by
    rw [hfrozen]
    ext v
    simp only [B, ContinuousLinearMap.comp_apply]
    rw [Trivialization.continuousLinearMapAt_symmL _ hpbase]
    exact (hf.symmL_fderiv_extChartAt_comp_apply hz v).symm
  dsimp only
  rw [TauCeti.riemannianJacobian_eq_normDet]
  -- The local name D packages the differential with the Riemannian tangent norm.
  change D.toLinearMap.normDet ≤
      r ^ Module.finrank ℝ F * (fderiv ℝ (A ∘ extChartAt I p ∘ f) x).toLinearMap.normDet ∧ _
  constructor
  · nth_rw 1 [hback]
    exact LinearMap.normDet_comp_le_of_norm_le _ B (hU hx).1.2.le
  · rw [hforward]
    exact LinearMap.normDet_comp_le_of_norm_le _ C (hU hx).2.le

end TauCeti
