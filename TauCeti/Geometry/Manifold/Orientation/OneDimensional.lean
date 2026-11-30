/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Circle
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.Flow.ClosedOrbit
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Orientation.TopForm.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Oriented parametrization of compact one-manifolds

A compact connected Hausdorff oriented smooth one-manifold without boundary admits a positively
oriented diffeomorphism from the unit circle taking one to any prescribed point. The flow of the
vector field dual to a positive one-form parametrizes the manifold with its primitive period.
-/

public section

open Bundle Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private theorem exists_vectorField_apply_eq_one (hdim : finrank ℝ E = 1)
    (φ : SmoothForm I M ℝ 1) (hφ : ∀ x, φ.val x ≠ 0) :
    ∃ v : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∧
      ∀ x, φ.val x (fun _ ↦ v x) = 1 := by
  let α := φ.degreeOneEquiv
  have hsurj (x : M) : Surjective (α x) :=
    surjective_of_ne_zero_of_finrank_eq_one (finrank_self ℝ)
      (mt SmoothForm.degreeOneEquiv_coe_eq_zero_iff.1 (hφ x))
  let e (x : M) : TangentSpace I x ≃L[ℝ] Trivial M ℝ x :=
    (LinearEquiv.ofBijective (α x).toLinearMap
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (show finrank ℝ (TangentSpace I x) = finrank ℝ ℝ by
          rw [finrank_tangentSpace, hdim, finrank_self])).2 (hsurj x),
        hsurj x⟩).toContinuousLinearEquiv
  have he : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)
        x (e x : TangentSpace I x →L[ℝ] Trivial M ℝ x)) := α.contMDiff
  refine ⟨fun x ↦ (e x).symm 1, ?_, fun x ↦ ?_⟩
  · exact ContMDiff.clm_bundle_apply he.clm_bundle_equiv_symm
      (Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, contMDiff_const⟩)
  · rw [← φ.degreeOneEquiv_apply_apply]
    exact (e x).apply_symm_apply 1

section Parametrization

private theorem circleMap_preserves_orientation
    (φ : SmoothForm I M ℝ 1) (o : Manifold.Orientation I M (Fin 1))
    (hφ : ∀ x (b : Basis (Fin 1) ℝ (TangentSpace I x)),
      0 < φ.val x b ↔ b.orientation = o.orientationAt x)
    {v : (x : M) → TangentSpace I x} (hvφ : ∀ x, φ.val x (fun _ ↦ v x) = 1)
    {p : ℝ} [Fact (0 < p)] (f : AddCircle p ≃ₘ^∞⟮𝓘(ℝ), I⟯ M)
    (hderiv : ∀ z, mfderiv 𝓘(ℝ) I f z = (1 : ℝ →L[ℝ] ℝ).smulRight (v (f z))) (z : AddCircle p) :
    Manifold.Orientation.IsOrientationPreservingAt (AddCircle.orientation p) o f z := by
  let b : Basis (Fin 1) ℝ (TangentSpace 𝓘(ℝ) z) := Basis.singleton (Fin 1) ℝ
  let e := f.mfderivToContinuousLinearEquiv (by simp) z
  have hb (i : Fin 1) : mfderiv 𝓘(ℝ) I f z (b i) = b.map e.toLinearEquiv i := by
    rw [Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
    exact (DFunLike.congr_fun (f.mfderivToContinuousLinearEquiv_coe (by simp) (x := z)) (b i)).symm
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_basis b _ hb).2
    (iff_of_true (AddCircle.orientationAt_orientation p z).symm ((hφ _ _).mp ?_))
  have hBV : ⇑(b.map e.toLinearEquiv) = fun _ ↦ v (f z) := by
    funext i
    -- The tangent space of the real-line model is definitionally ℝ.
    have hbi : Eq (α := ℝ) (b i) 1 := Basis.singleton_apply (Fin 1) ℝ i
    rw [← hb, hderiv, hbi]
    exact one_smul ℝ _
  rw [hBV, hvφ]
  exact one_pos

variable [T2Space M] [BoundarylessManifold I M] [CompactSpace M] [PreconnectedSpace M]

/-- A compact preconnected Hausdorff oriented smooth one-manifold without boundary admits
a positively oriented parametrization by the unit circle taking one to any prescribed point. -/
theorem exists_diffeomorph_circle_apply_one_eq_isOrientationPreservingAt
    (o : Manifold.Orientation I M (Fin 1)) (x : M) :
    ∃ e : Circle ≃ₘ^∞⟮𝓡 1, I⟯ M, e 1 = x ∧
      ∀ z, Manifold.Orientation.IsOrientationPreservingAt circleOrientation o e z := by
  have hdim : finrank ℝ E = 1 := by
    simpa [finrank_tangentSpace] using o.finrank_tangentSpace_eq x
  obtain ⟨φ, hφ, hpos⟩ := exists_topForm_of_orientation o
  obtain ⟨v, hv, hvφ⟩ := exists_vectorField_apply_eq_one hdim φ hφ
  have hv0 (y : M) : v y ≠ 0 := by
    intro hy
    have h := hvφ y
    rw [← φ.degreeOneEquiv_apply_apply, hy, map_zero] at h
    exact zero_ne_one h
  have hcomplete := isCompleteVectorField_of_compactSpace (hv.of_le (by simp))
  let ϕ := globalFlow v (hv.of_le (by simp)) hcomplete
  have hlocal (y : M) : IsLocalDiffeomorph 𝓘(ℝ) I ∞ (fun t ↦ ϕ t y) :=
    isLocalDiffeomorph_of_hasMFDerivAt_smulRight
      ((contMDiff_globalFlow_uncurry hcomplete (n := ⊤) (by simp) hv).comp
        (contMDiff_id.prodMk contMDiff_const)) (by simp) hdim (fun t ↦ hv0 (ϕ t y))
      (isMIntegralCurve_globalFlow _ hcomplete y)
  have horbit : ϕ.orbit x = univ := by
    let : AddAction ℝ M := ϕ.toAddAction
    exact addOrbit_eq_univ_of_forall_isOpen_addOrbit (G := ℝ)
      (fun y ↦ (hlocal y).isOpen_range) x
  obtain ⟨t, ht, htx⟩ :=
    ϕ.exists_pos_eq_self_of_isOpenMap_of_surjective x (hlocal x).isOpenMap (range_eq_univ.mp horbit)
  let γ : Flow.PeriodicTrajectory ϕ :=
    ⟨x, t, ht, htx, exists_globalFlow_ne_self _ hcomplete (hv0 x)⟩
  have hderiv := hasMFDerivAt_circleMap_globalFlow (hv.of_le (by simp)) hcomplete γ.primitive
  have hmap := isLocalDiffeomorph_of_hasMFDerivAt_smulRight
    (contMDiff_circleMap_globalFlow hcomplete (n := ⊤) (by simp) hv γ.primitive)
    (by simp) hdim (fun z ↦ hv0 (γ.primitive.circleMap z)) hderiv
  let e := hmap.diffeomorphOfBijective ⟨γ.circleMap_primitive_injective,
    range_eq_univ.mp (by rw [γ.primitive.range_circleMap, γ.point_primitive]; exact horbit)⟩
  have he : ⇑e = γ.primitive.circleMap := IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
  let q := AddCircle.diffeomorphCircle γ.primitive.period ∞
  have hq : q 0 = 1 := by
    rw [show q 0 = q (0 : ℝ) by simp, AddCircle.diffeomorphCircle_apply_mk]
    simp
  refine ⟨q.symm.trans e, ?_, fun z ↦ ?_⟩
  · have hz : q.symm 1 = 0 := q.injective (by simp [hq])
    rw [Diffeomorph.coe_trans, comp_apply, hz, he,
      Flow.PeriodicTrajectory.circleMap_zero, γ.point_primitive]
  · have hqz : Manifold.Orientation.IsOrientationPreservingAt (AddCircle.orientation _)
        circleOrientation q (q.symm z) := by
      rw [AddCircle.coe_diffeomorphCircle]
      exact AddCircle.isOrientationPreservingAt_toCircle γ.primitive.period (q.symm z)
    have hez := circleMap_preserves_orientation φ o hpos hvφ e
      (fun y ↦ by rw [he]; exact (hderiv y).mfderiv) (q.symm z)
    exact hez.comp (hqz.diffeomorph_symm (by simp))

end Parametrization

end TauCeti
