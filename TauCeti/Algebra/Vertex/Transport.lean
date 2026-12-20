/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module
public import TauCeti.Algebra.Vertex.Hom
public import Mathlib.Algebra.Algebra.Equiv

/-! # Transport of formal vertex algebras along linear equivalences

Conjugation transports every state field and every integer mode, together with
vacuum, translation, creation and locality. The equivalence to the original
algebra is explicit; no conditions on a basis or on the characteristic are used.
-/
public section
noncomputable section
open scoped VertexOperator
variable {R V W X : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
namespace TauCeti.FormalVertexAxioms

/-- Push a formal vertex algebra to a linearly equivalent module. -/
def transport (A : TauCeti.FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    TauCeti.FormalVertexAxioms R W where
  field := e.conjVertexOperator ∘ₗ A.field ∘ₗ e.symm.toLinearMap
  vacuum := e A.vacuum
  translation := e.conjAlgEquiv R A.translation
  translation_vacuum := by
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, e.symm_apply_apply, A.translation_vacuum, map_zero]
  ncoeff_field_vacuum n := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      e.symm_apply_apply, LinearEquiv.ncoeff_conjVertexOperator, A.ncoeff_field_vacuum]
    split_ifs <;> simp only [map_one, map_zero]
  ncoeff_field_apply_vacuum_of_nonneg a n hn := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ncoeff_conjVertexOperator, LinearEquiv.conjAlgEquiv_apply,
      e.symm_apply_apply, A.ncoeff_field_apply_vacuum_of_nonneg _ n hn, map_zero]
  ncoeff_neg_one_field_apply_vacuum a := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ncoeff_conjVertexOperator, LinearEquiv.conjAlgEquiv_apply,
      e.symm_apply_apply, A.ncoeff_neg_one_field_apply_vacuum, e.apply_symm_apply]
  field_translation a := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.conjAlgEquiv_apply, e.symm_apply_apply,
      A.field_translation, LinearEquiv.conjVertexOperator_derivative]
  lie_translation_ncoeff a n := by
    have h := congrArg (e.conjAlgEquiv R) (A.lie_translation_ncoeff (e.symm a) n)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ncoeff_conjVertexOperator, Ring.lie_def, map_sub, map_mul,
      VertexOperator.ncoeff_derivative, map_zsmul] using h
  exists_isLocalOfOrder a b := by
    obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder (e.symm a) (e.symm b)
    exact ⟨N, hN.transport e⟩

/-- The complete transported state-field map is conjugated by the supplied equivalence. -/
@[simp] theorem transport_field (A : TauCeti.FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    (A.transport e).field = e.conjVertexOperator ∘ₗ A.field ∘ₗ e.symm.toLinearMap := (rfl)

/-- The transported vacuum is the image of the genuine original vacuum. -/
@[simp] theorem transport_vacuum (A : TauCeti.FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    (A.transport e).vacuum = e A.vacuum := (rfl)

/-- Translation on every transported state is conjugated original translation. -/
@[simp] theorem transport_translation_apply (A : TauCeti.FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (w : W) :
    (A.transport e).translation w = e (A.translation (e.symm w)) := by
  calc
    (A.transport e).translation w = (e.conjAlgEquiv R A.translation) w := rfl
    _ = e (A.translation (e.symm w)) := by
      simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]

-- The simp normal form uses transport_field and the lower ncoeff transport API.
/-- The complete state-field dictionary retains all states and integer modes. -/
theorem ncoeff_transport_field_apply (A : TauCeti.FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (a b : W) (n : ℤ) :
    (((A.transport e).field a)[[n]]) b =
      e (((A.field (e.symm a))[[n]]) (e.symm b)) := by
  simp only [transport_field, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ncoeff_conjVertexOperator, LinearEquiv.conjAlgEquiv_apply]

/-- The original linear equivalence becomes an equivalence of formal vertex algebras. -/
def transportEquiv (A : TauCeti.FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    A.Equiv (A.transport e) where
  toLinearEquiv := e
  map_vacuum' := (transport_vacuum A e).symm
  map_ncoeff_field_apply' a b n := by
    simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, e.symm_apply_apply] using
      (ncoeff_transport_field_apply A e (e a) (e b) n).symm

/-- The transported equivalence acts by the supplied change of coordinates. -/
@[simp] theorem transportEquiv_apply (A : TauCeti.FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (v : V) : A.transportEquiv e v = e v := (rfl)

/-- The transported equivalence has exactly the supplied underlying linear equivalence. -/
@[simp] theorem toLinearEquiv_transportEquiv (A : TauCeti.FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) : (A.transportEquiv e).toLinearEquiv = e := (rfl)

/-- Identity coordinates preserve the entire formal vertex algebra. -/
@[simp] theorem transport_refl (A : TauCeti.FormalVertexAxioms R V) :
    A.transport (LinearEquiv.refl R V) = A := by
  apply TauCeti.FormalVertexAxioms.ext
  apply LinearMap.ext
  intro a
  apply VertexOperator.ext_ncoeff
  intro n
  apply LinearMap.ext
  intro b
  simp only [TauCeti.FormalVertexAxioms.ncoeff_transport_field_apply,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply]

/-- Two changes of coordinates preserve the full all-state and integer-mode dictionary. -/
theorem transport_trans (A : TauCeti.FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (f : W ≃ₗ[R] X) :
    (A.transport e).transport f = A.transport (e.trans f) := by
  apply TauCeti.FormalVertexAxioms.ext
  apply LinearMap.ext
  intro a
  apply VertexOperator.ext_ncoeff
  intro n
  apply LinearMap.ext
  intro b
  simp only [TauCeti.FormalVertexAxioms.ncoeff_transport_field_apply,
    LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply]

/-- Changing coordinates and then returning preserves the entire formal vertex algebra. -/
@[simp] theorem transport_symm (A : TauCeti.FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) : (A.transport e).transport e.symm = A := by
  rw [transport_trans, LinearEquiv.self_trans_symm, transport_refl]
end TauCeti.FormalVertexAxioms
