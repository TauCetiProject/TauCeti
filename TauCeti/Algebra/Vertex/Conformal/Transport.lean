/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module
public import TauCeti.Algebra.Vertex.Graded.Transport
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
/-! # Transport of complete bounded-below vertex operator algebras

A linear equivalence transports all integer weight spaces, their finite-dimensionality,
the conformal state, central charge, and all Virasoro relations. CFT type is retained.
-/
public section
noncomputable section
open scoped VertexOperator
namespace TauCeti
variable {K V W X : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]
namespace VertexOperatorAlgebraAxioms
/-- Transport the full VOA, including its bounded-below integer grading and conformal data. -/
def transport (A : VertexOperatorAlgebraAxioms K V) (e : V ≃ₗ[K] W) :
    VertexOperatorAlgebraAxioms K W where
  toFormalVertexAxioms := A.toFormalVertexAxioms.transport e
  grading d := (A.grading d).map e.toLinearMap
  isInternal_grading := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨(iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap e)).mpr
      A.isInternal_grading.submodule_iSupIndep, ?_⟩
    rw [← Submodule.map_iSup, A.isInternal_grading.submodule_iSup_eq_top,
      Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  finiteDimensional_grading d := by
    let := A.finiteDimensional_grading d
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective (A.grading d)).finiteDimensional
  vacuum_mem_grading_zero := ⟨A.vacuum, A.vacuum_mem_grading_zero, rfl⟩
  hasWeight_field := by
    intro d v hv
    obtain ⟨a, ha, rfl⟩ := hv
    rw [VertexOperator.hasWeight_def]
    intro q n w hw
    obtain ⟨b, hb, rfl⟩ := hw
    simp only [FormalVertexAxioms.ncoeff_transport_field_apply,
      LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
    exact ⟨_, (A.hasWeight_field ha).map_mem n hb, rfl⟩
  conformalVector := e A.conformalVector
  conformalVector_mem_grading_two := ⟨_, A.conformalVector_mem_grading_two, rfl⟩
  centralCharge := A.centralCharge
  centralCharge_eq_zero_of_subsingleton hW := by
    apply A.centralCharge_eq_zero_of_subsingleton
    exact ⟨fun x y ↦ e.injective (@Subsingleton.elim W hW (e x) (e y))⟩
  virasoro m n := by
    have h := congrArg (e.conjAlgEquiv K) (A.virasoro m n)
    simpa only [FormalVertexAxioms.ncoeff_transport_field_apply,
      FormalVertexAxioms.transport, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      e.symm_apply_apply, VertexOperator.ncoeff_transport, Ring.lie_def,
      map_sub, map_mul, map_add, map_smul, map_one, map_zero, apply_ite] using h
  ncoeff_one_field_conformalVector_apply := by
    intro d v hv
    obtain ⟨a, ha, rfl⟩ := hv
    simp only [FormalVertexAxioms.ncoeff_transport_field_apply,
      LinearEquiv.coe_toLinearMap, e.symm_apply_apply,
      A.ncoeff_one_field_conformalVector_apply ha, map_smul]
  field_ncoeff_zero_field_conformalVector_apply v := by
    have h := congrArg (VertexOperator.transport e)
      (A.field_ncoeff_zero_field_conformalVector_apply (e.symm v))
    simpa only [FormalVertexAxioms.transport, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, VertexOperator.ncoeff_transport,
      LinearEquiv.conjAlgEquiv_apply, e.symm_apply_apply,
      VertexOperator.transport_derivative] using h
  grading_bounded_below := by
    obtain ⟨N, hN⟩ := A.grading_bounded_below
    exact ⟨N, fun d hd ↦ by rw [hN d hd, Submodule.map_bot]⟩
/-- The full transported VOA retains its formal parent. -/
@[simp] theorem transport_toFormalVertexAxioms (A : VertexOperatorAlgebraAxioms K V)
    (e : V ≃ₗ[K] W) :
    (A.transport e).toFormalVertexAxioms = A.toFormalVertexAxioms.transport e := by
  simp only [transport]
/-- Every signed homogeneous space is the image of its original space. -/
@[simp] theorem transport_grading (A : VertexOperatorAlgebraAxioms K V)
    (e : V ≃ₗ[K] W) (d : ℤ) : (A.transport e).grading d = (A.grading d).map e.toLinearMap := by
  simp only [transport]
/-- The transported conformal state is its actual linear image. -/
@[simp] theorem transport_conformalVector (A : VertexOperatorAlgebraAxioms K V)
    (e : V ≃ₗ[K] W) : (A.transport e).conformalVector = e A.conformalVector := by
  simp only [transport]
/-- The normalized central charge is retained without a nontriviality assumption. -/
@[simp] theorem transport_centralCharge (A : VertexOperatorAlgebraAxioms K V)
    (e : V ≃ₗ[K] W) : (A.transport e).centralCharge = A.centralCharge := by
  simp only [transport]


/-- Identity coordinates preserve all signed VOA weights and the normalized charge. -/
@[simp] theorem transport_refl (A : TauCeti.VertexOperatorAlgebraAxioms K V) :
    A.transport (LinearEquiv.refl K V) = A := by
  apply TauCeti.VertexOperatorAlgebraAxioms.ext
  · simpa only [TauCeti.VertexOperatorAlgebraAxioms.transport_toFormalVertexAxioms]
      using FormalVertexAxioms.transport_refl A.toFormalVertexAxioms
  · simp only [TauCeti.VertexOperatorAlgebraAxioms.transport_conformalVector,
      LinearEquiv.refl_apply]

/-- Successive changes of coordinates preserve the complete VOA structure. -/
theorem transport_trans (A : TauCeti.VertexOperatorAlgebraAxioms K V)
    (e : V ≃ₗ[K] W) (f : W ≃ₗ[K] X) :
    (A.transport e).transport f = A.transport (e.trans f) := by
  apply TauCeti.VertexOperatorAlgebraAxioms.ext
  · simpa only [TauCeti.VertexOperatorAlgebraAxioms.transport_toFormalVertexAxioms]
      using FormalVertexAxioms.transport_trans A.toFormalVertexAxioms e f
  · simp only [TauCeti.VertexOperatorAlgebraAxioms.transport_conformalVector,
      LinearEquiv.trans_apply]

/-- An inverse coordinate change recovers the whole VOA without extra hypotheses. -/
@[simp] theorem transport_symm (A : TauCeti.VertexOperatorAlgebraAxioms K V) (e : V ≃ₗ[K] W) :
    (A.transport e).transport e.symm = A := by
  rw [transport_trans, LinearEquiv.self_trans_symm, transport_refl]
end VertexOperatorAlgebraAxioms
namespace CFTTypeVertexOperatorAlgebraAxioms
/-- A complete CFT-type structure transports along the same carrier equivalence. -/
def transport (A : CFTTypeVertexOperatorAlgebraAxioms K V) (e : V ≃ₗ[K] W) :
    CFTTypeVertexOperatorAlgebraAxioms K W where
  toVertexOperatorAlgebraAxioms := A.toVertexOperatorAlgebraAxioms.transport e
  grading_zero := by
    rw [VertexOperatorAlgebraAxioms.transport_grading, A.grading_zero, Submodule.map_span]
    simp only [Set.image_singleton, LinearEquiv.coe_toLinearMap,
      VertexOperatorAlgebraAxioms.transport_toFormalVertexAxioms,
      FormalVertexAxioms.transport_vacuum]
  grading_eq_bot_of_neg d hd := by
    rw [VertexOperatorAlgebraAxioms.transport_grading,
      A.grading_eq_bot_of_neg d hd, Submodule.map_bot]
/-- CFT transport retains the complete transported VOA parent. -/
@[simp] theorem transport_toVertexOperatorAlgebraAxioms
    (A : CFTTypeVertexOperatorAlgebraAxioms K V) (e : V ≃ₗ[K] W) :
    (A.transport e).toVertexOperatorAlgebraAxioms =
      A.toVertexOperatorAlgebraAxioms.transport e := by
  simp only [transport]


/-- Forgetting conformal data commutes with transport of the entire natural graded structure. -/
@[simp] theorem transport_toGradedFormalVertexAxioms
    (A : CFTTypeVertexOperatorAlgebraAxioms K V) (e : V ≃ₗ[K] W) :
    (A.transport e).toGradedFormalVertexAxioms = A.toGradedFormalVertexAxioms.transport e := by
  apply GradedFormalVertexAxioms.ext
  · simp only [toGradedFormalVertexAxioms_toFormalVertexAxioms,
      transport_toVertexOperatorAlgebraAxioms,
      VertexOperatorAlgebraAxioms.transport_toFormalVertexAxioms,
      GradedFormalVertexAxioms.transport_toFormalVertexAxioms]
  · funext n
    simp only [toGradedFormalVertexAxioms_grading,
      transport_toVertexOperatorAlgebraAxioms,
      VertexOperatorAlgebraAxioms.transport_grading,
      GradedFormalVertexAxioms.transport_grading]

/-- Identity coordinates preserve the complete CFT-type structure. -/
@[simp] theorem transport_refl (A : TauCeti.CFTTypeVertexOperatorAlgebraAxioms K V) :
    A.transport (LinearEquiv.refl K V) = A := by
  apply TauCeti.CFTTypeVertexOperatorAlgebraAxioms.ext
  simpa only [TauCeti.CFTTypeVertexOperatorAlgebraAxioms.transport_toVertexOperatorAlgebraAxioms]
    using VertexOperatorAlgebraAxioms.transport_refl A.toVertexOperatorAlgebraAxioms

/-- Successive coordinate changes preserve every CFT-type axiom. -/
theorem transport_trans (A : TauCeti.CFTTypeVertexOperatorAlgebraAxioms K V)
    (e : V ≃ₗ[K] W) (f : W ≃ₗ[K] X) :
    (A.transport e).transport f = A.transport (e.trans f) := by
  apply TauCeti.CFTTypeVertexOperatorAlgebraAxioms.ext
  simpa only [TauCeti.CFTTypeVertexOperatorAlgebraAxioms.transport_toVertexOperatorAlgebraAxioms]
    using VertexOperatorAlgebraAxioms.transport_trans A.toVertexOperatorAlgebraAxioms e f

/-- Inverse coordinates recover the whole CFT, including its signed grading and charge. -/
@[simp] theorem transport_symm (A : TauCeti.CFTTypeVertexOperatorAlgebraAxioms K V)
    (e : V ≃ₗ[K] W) :
    (A.transport e).transport e.symm = A := by
  rw [transport_trans, LinearEquiv.self_trans_symm, transport_refl]
end CFTTypeVertexOperatorAlgebraAxioms
end TauCeti
