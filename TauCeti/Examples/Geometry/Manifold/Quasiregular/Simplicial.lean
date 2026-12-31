/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Simplicial
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Manifold

/-!
# Checks for the quasiregularity of simplicial maps

Checks for `TauCeti.IsSmoothTriangulation.outerDistortion_simplicialManifoldMap` and for the weak
differential of a piecewise `C¹` map (`TauCeti.IsSmoothTriangulation.ae_eq_mfderiv`).

* For the identity simplicial map of a nonempty triangulated manifold, the supremum `K_p` of the
  pointwise outer distortions is one (`TauCeti.SimplicialQuasiregularChecks.iSup_eq_one`).
* A simplicial map which identifies some, but not all, of the vertices of a top simplex is not
  quasiregular (`TauCeti.SimplicialQuasiregularChecks.not_isQuasiregularMap`): on the open simplex
  its Jacobian vanishes and its differential does not. So degenerate simplicial maps are in general
  not quasiregular, although constant ones are.
* The zero map at one point `x₀` and the identity elsewhere is a weak differential of the identity
  (`TauCeti.SimplicialQuasiregularChecks.hasWeakMFDerivMap_ite_id`). So a weak differential need
  not agree with the differential at every point of an open simplex.
-/

public section

open Set Module Filter Bundle MeasureTheory AbstractSimplicialComplex
open TauCeti.SetLike TauCeti.Manifold.Orientation
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open scoped ENNReal Manifold

namespace TauCeti.SimplicialQuasiregularChecks

variable {α β : Type*} [DecidableEq β]
  {K₁ : AbstractSimplicialComplex α} {K₂ : AbstractSimplicialComplex β}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The zero map at one point `x₀` and the identity elsewhere is a weak differential of the identity
of a manifold of positive dimension. -/
theorem hasWeakMFDerivMap_ite_id [Nontrivial E] [DecidableEq M] (x₀ : M) :
    HasWeakMFDerivMap I I (id : M → M)
      (fun x ↦ if x = x₀ then 0 else ContinuousLinearMap.id ℝ (TangentSpace I x)) := by
  refine hasWeakMFDerivMap_id.congr_ae_deriv ?_
  filter_upwards [((countable_singleton x₀).isNullSet (I := I)).compl_mem_ae] with x hx
  exact (ite_eq_right hx).symm

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} [NeZero n] {oM : Manifold.Orientation I M (Fin n)}
  {oN : Manifold.Orientation J N (Fin n)}
  {κ₁ : Realization K₁ ≃ₜ M} {κ₂ : Realization K₂ ≃ₜ N}
  {s : SimplicialMap K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex}

/-- For the identity simplicial map of a nonempty triangulated manifold, the supremum of the
pointwise outer distortions is one. -/
theorem iSup_eq_one [DecidableEq α] [Nonempty M] (h₁ : IsSmoothTriangulation I 1 κ₁) :
    (⨆ (y : M) (_ : (κ₁.symm y).val.support.card = finrank ℝ E + 1),
      letI := oM.fact_finrank_tangentSpace y
      letI := oM.fact_finrank_tangentSpace
        (simplicialManifoldMap κ₁ κ₁ (.id K₁.toPreAbstractSimplicialComplex) y)
      (oM.orientationAt y).outerDistortion
        (oM.orientationAt
          (simplicialManifoldMap κ₁ κ₁ (.id K₁.toPreAbstractSimplicialComplex) y))
        (mfderiv I I (simplicialManifoldMap κ₁ κ₁ (.id K₁.toPreAbstractSimplicialComplex))
          y).toLinearMap) = 1 := by
  refine le_antisymm ?_ (isOrientationPreservingSimplicialMap_id oM κ₁).one_le_iSup_outerDistortion
  have h := h₁.outerDistortion_simplicialManifoldMap (oM := oM) (oN := oM)
    (s := .id K₁.toPreAbstractSimplicialComplex) h₁
  rw [simplicialManifoldMap_id, ContinuousMap.coe_id, outerDistortion_id] at h
  rw [simplicialManifoldMap_id, ContinuousMap.coe_id]
  exact (le_max_right _ _).trans h.ge

/-- **Partially degenerate simplicial maps are not quasiregular.** If a simplicial map identifies
some of the vertices of a simplex with `dim M + 1` vertices, but not all of them, then it is not
quasiregular. -/
theorem not_isQuasiregularMap (h₁ : IsSmoothTriangulation I 1 κ₁)
    (h₂ : IsSmoothTriangulation J 1 κ₂) (σ : Face K₁) (hcard : σ.val.card = finrank ℝ E + 1)
    (hlt : (σ.val.image s).card < σ.val.card) (hone : 1 < (σ.val.image s).card) :
    ¬ IsQuasiregularMap oM oN (simplicialManifoldMap κ₁ κ₂ s) := by
  intro hp
  obtain ⟨x, hx⟩ := exists_support_eq σ.property
  let := oM.fact_finrank_tangentSpace (κ₁ x)
  let := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s (κ₁ x))
  have hnhds := image_range_faceInclusion_mem_nhds I κ₁ σ hcard ⟨x, hx, rfl⟩
  have hrank := h₁.finrank_range_mfderivWithin_simplicialManifoldMap (s := s) h₂ σ hcard
    (mem_of_mem_nhds hnhds)
  rw [mfderivWithin_of_mem_nhds hnhds] at hrank
  -- The differential at `κ₁ x` has rank between `1` and `dim M - 1`.
  have hJ : (oM.orientationAt (κ₁ x)).orientedJacobian
      (oN.orientationAt (simplicialManifoldMap κ₁ κ₂ s (κ₁ x)))
      (mfderiv I J (simplicialManifoldMap κ₁ κ₂ s) (κ₁ x)).toLinearMap = 0 := by
    by_contra hne
    have hdim : finrank ℝ (TangentSpace I (κ₁ x)) = finrank ℝ E := finrank_tangentSpace _
    have := LinearMap.finrank_range_of_inj
      ((_root_.Orientation.orientedJacobian_ne_zero_iff _ _).1 hne).injective
    omega
  have hne : (mfderiv I J (simplicialManifoldMap κ₁ κ₂ s) (κ₁ x)).toLinearMap ≠ 0 := by
    intro h₀
    rw [h₀, LinearMap.range_zero, finrank_bot] at hrank
    omega
  have hle := ((h₁.outerDistortion_simplicialManifoldMap_le_iff (oM := oM) (oN := oN) (s := s)
    h₂).1 le_rfl).2 (κ₁ x) (by rw [κ₁.symm_apply_apply, hx, hcard])
  rw [_root_.Orientation.outerDistortion_of_nonpos _ _ hJ.le hne] at hle
  exact (isQuasiregularMap_iff_outerDistortion_lt_top.1 hp).not_ge hle

end TauCeti.SimplicialQuasiregularChecks
