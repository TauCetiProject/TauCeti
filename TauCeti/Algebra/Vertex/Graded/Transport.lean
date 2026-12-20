/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
module
public import TauCeti.Algebra.Vertex.Graded
public import TauCeti.Algebra.Vertex.Transport

/-! # Transport of every graded vertex mode

The linear equivalence maps the internal weight spaces. The transported formal
vertex algebra retains both the weight shift and vanishing of every integer mode.
No conformal state, finite-dimensionality or characteristic assumption is required.
-/
public section
noncomputable section
open scoped VertexOperator
namespace TauCeti.GradedFormalVertexAxioms
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Push all homogeneous spaces and the genuine vertex structure to an equivalent carrier. -/
def transport (A : GradedFormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    GradedFormalVertexAxioms R W where
  toFormalVertexAxioms := A.toFormalVertexAxioms.transport e
  grading p := (A.grading p).map e.toLinearMap
  isInternal_grading := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨?_, ?_⟩
    · exact (iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap e)).mpr
        A.isInternal_grading.submodule_iSupIndep
    · rw [← Submodule.map_iSup, A.isInternal_grading.submodule_iSup_eq_top]
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  grading_zero := by
    rw [A.grading_zero, Submodule.map_span]
    simp only [Set.image_singleton, LinearEquiv.coe_toLinearMap,
      FormalVertexAxioms.transport_vacuum]
  ncoeff_field_apply_mem_grading := by
    intro p q r n a b ha hb hr
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    simp only [FormalVertexAxioms.ncoeff_transport_field_apply,
      LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
    exact ⟨_, A.ncoeff_field_apply_mem_grading hv hw hr, rfl⟩
  ncoeff_field_apply_eq_zero := by
    intro p q n a b ha hb hn
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    simp only [FormalVertexAxioms.ncoeff_transport_field_apply,
      LinearEquiv.coe_toLinearMap, e.symm_apply_apply,
      A.ncoeff_field_apply_eq_zero hv hw hn, map_zero]

/-- The graded construction retains its transported formal parent. -/
@[simp] theorem transport_toFormalVertexAxioms (A : GradedFormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) :
    (A.transport e).toFormalVertexAxioms = A.toFormalVertexAxioms.transport e := by
  simp only [transport]

/-- Every homogeneous space is the image of its original space. -/
@[simp] theorem transport_grading (A : GradedFormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (p : ℕ) :
    (A.transport e).grading p = (A.grading p).map e.toLinearMap := by
  simp only [transport]
end TauCeti.GradedFormalVertexAxioms
