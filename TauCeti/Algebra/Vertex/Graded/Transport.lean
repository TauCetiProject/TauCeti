/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Vertex.Graded
public import TauCeti.Algebra.Vertex.Transport

/-! # Transport of every graded vertex mode

The linear equivalence maps the internal weight spaces. The transported formal
vertex algebra retains the prescribed weight shifts of integer modes; modes vanish
when their resulting output weight is negative.
No conformal state, finite-dimensionality or characteristic assumption is required.
-/
public section
noncomputable section
open scoped VertexOperator
namespace TauCeti.GradedFormalVertexAxioms
variable {R V W X : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]

/-- Push all homogeneous spaces and the genuine vertex structure to an equivalent carrier. -/
def transport (A : GradedFormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    GradedFormalVertexAxioms R W where
  toFormalVertexAxioms := A.toFormalVertexAxioms.transport e
  grading p := (A.grading p).map e.toLinearMap
  isInternal_grading := A.isInternal_grading.map_linearEquiv e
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
    (A.transport e).toFormalVertexAxioms = A.toFormalVertexAxioms.transport e := (rfl)

/-- Every homogeneous space is the image of its original space. -/
@[simp] theorem transport_grading (A : GradedFormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (p : ℕ) :
    (A.transport e).grading p = (A.grading p).map e.toLinearMap := (rfl)

/-- Identity coordinates preserve the complete graded formal vertex algebra. -/
@[simp] theorem transport_refl (A : GradedFormalVertexAxioms R V) :
    A.transport (LinearEquiv.refl R V) = A := by
  apply GradedFormalVertexAxioms.ext
  · exact A.toFormalVertexAxioms.transport_refl
  · funext p
    simp only [transport_grading, LinearEquiv.refl_toLinearMap, Submodule.map_id]

/-- Consecutive coordinate changes compose on the full bundle and all weight spaces. -/
theorem transport_trans (A : GradedFormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (f : W ≃ₗ[R] X) :
    (A.transport e).transport f = A.transport (e.trans f) := by
  apply GradedFormalVertexAxioms.ext
  · exact A.toFormalVertexAxioms.transport_trans e f
  · funext p
    simp only [transport_grading]
    exact (Submodule.map_comp e.toLinearMap f.toLinearMap (A.grading p)).symm

/-- A coordinate change followed by its inverse restores the entire graded bundle. -/
@[simp] theorem transport_symm (A : GradedFormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    (A.transport e).transport e.symm = A := by
  rw [transport_trans, e.self_trans_symm, transport_refl]
end TauCeti.GradedFormalVertexAxioms
