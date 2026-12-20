/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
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
namespace VertexOperator

/-- Conjugate a field by a linear equivalence, preserving all integer modes.
The existing Hahn-series map preserves the support bound coefficientwise. -/
@[expose] def transport (e : V ≃ₗ[R] W) : VertexOperator R V →ₗ[R] VertexOperator R W where
  toFun A :=
    { toFun := fun x => HahnModule.of R
        (((HahnModule.of R).symm (A (e.symm x))).map e)
      map_add' x y := by
        apply HahnModule.ext
        funext j
        change e ((HVertexOperator.coeff A j) (e.symm (x + y))) =
          e ((HVertexOperator.coeff A j) (e.symm x)) +
            e ((HVertexOperator.coeff A j) (e.symm y))
        simp only [map_add]
      map_smul' r x := by
        apply HahnModule.ext
        funext j
        change e ((HVertexOperator.coeff A j) (e.symm (r • x))) =
          r • e ((HVertexOperator.coeff A j) (e.symm x))
        simp only [map_smul] }
  map_add' A B := by
    apply LinearMap.ext
    intro x
    apply HahnModule.ext
    funext j
    change e ((HVertexOperator.coeff (A + B) j) (e.symm x)) =
      e ((HVertexOperator.coeff A j) (e.symm x)) + e ((HVertexOperator.coeff B j) (e.symm x))
    simp only [map_add, Pi.add_apply, LinearMap.add_apply]
  map_smul' r A := by
    apply LinearMap.ext
    intro x
    apply HahnModule.ext
    funext j
    change e ((HVertexOperator.coeff (r • A) j) (e.symm x)) =
      r • e ((HVertexOperator.coeff A j) (e.symm x))
    simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply]

/-- Every normalized coefficient is the conjugate endomorphism. -/
@[simp] theorem ncoeff_transport (e : V ≃ₗ[R] W) (A : VertexOperator R V) (n : ℤ) :
    (transport e A)[[n]] = e.conjAlgEquiv R (A[[n]]) := by
  apply LinearMap.ext
  intro x
  rfl

/-- Field transport commutes with formal differentiation. -/
@[simp] theorem transport_derivative (e : V ≃ₗ[R] W) (A : VertexOperator R V) :
    transport e (derivative A) = derivative (transport e A) := by
  apply ext_ncoeff
  intro n
  simp only [ncoeff_transport, ncoeff_derivative, map_zsmul]

/-- Conjugation preserves the exact locality order for all integer coefficients. -/
theorem IsLocalOfOrder.transport {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (e : V ≃ₗ[R] W) :
    (transport e A).IsLocalOfOrder (transport e B) N := by
  rw [VertexOperator.isLocalOfOrder_iff]
  intro m n
  have hmap := congrArg (e.conjAlgEquiv R) ((VertexOperator.isLocalOfOrder_iff.mp h) m n)
  simpa only [ncoeff_transport, map_sum, map_nsmul, map_zsmul, map_sub,
    map_mul, map_zero] using hmap
end VertexOperator

namespace TauCeti.FormalVertexAxioms

/-- Push a formal vertex algebra to a linearly equivalent module. -/
@[expose] def transport (A : TauCeti.FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    TauCeti.FormalVertexAxioms R W where
  field := VertexOperator.transport e ∘ₗ A.field ∘ₗ e.symm.toLinearMap
  vacuum := e A.vacuum
  translation := e.conjAlgEquiv R A.translation
  translation_vacuum := by
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, e.symm_apply_apply, A.translation_vacuum, map_zero]
  ncoeff_field_vacuum n := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      e.symm_apply_apply, VertexOperator.ncoeff_transport, A.ncoeff_field_vacuum]
    split_ifs <;> simp only [map_one, map_zero]
  ncoeff_field_apply_vacuum_of_nonneg a n hn := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      VertexOperator.ncoeff_transport, LinearEquiv.conjAlgEquiv_apply,
      e.symm_apply_apply, A.ncoeff_field_apply_vacuum_of_nonneg _ n hn, map_zero]
  ncoeff_neg_one_field_apply_vacuum a := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      VertexOperator.ncoeff_transport, LinearEquiv.conjAlgEquiv_apply,
      e.symm_apply_apply, A.ncoeff_neg_one_field_apply_vacuum, e.apply_symm_apply]
  field_translation a := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.conjAlgEquiv_apply, e.symm_apply_apply,
      A.field_translation, VertexOperator.transport_derivative]
  lie_translation_ncoeff a n := by
    have h := congrArg (e.conjAlgEquiv R) (A.lie_translation_ncoeff (e.symm a) n)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      VertexOperator.ncoeff_transport, Ring.lie_def, map_sub, map_mul,
      VertexOperator.ncoeff_derivative, map_zsmul] using h
  exists_isLocalOfOrder a b := by
    obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder (e.symm a) (e.symm b)
    exact ⟨N, hN.transport e⟩

/-- The transported vacuum is the image of the genuine original vacuum. -/
@[simp] theorem transport_vacuum (A : TauCeti.FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    (A.transport e).vacuum = e A.vacuum := rfl

/-- Translation on every transported state is conjugated original translation. -/
@[simp] theorem transport_translation_apply (A : TauCeti.FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (w : W) :
    (A.transport e).translation w = e (A.translation (e.symm w)) := rfl

/-- The complete state-field dictionary retains all states and integer modes. -/
@[simp] theorem ncoeff_transport_field_apply (A : TauCeti.FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (a b : W) (n : ℤ) :
    (((A.transport e).field a)[[n]]) b =
      e (((A.field (e.symm a))[[n]]) (e.symm b)) := by
  simp only [transport, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    VertexOperator.ncoeff_transport, LinearEquiv.conjAlgEquiv_apply]

/-- The original linear equivalence becomes an equivalence of formal vertex algebras. -/
def transportEquiv (A : TauCeti.FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    A.Equiv (A.transport e) where
  toLinearEquiv := e
  map_vacuum' := rfl
  map_ncoeff_field_apply' a b n := by
    change e (((A.field a)[[n]]) b) = (((A.transport e).field (e a))[[n]]) (e b)
    rw [ncoeff_transport_field_apply, e.symm_apply_apply, e.symm_apply_apply]
/-- The transported equivalence has exactly the supplied underlying linear equivalence. -/
@[simp] theorem toLinearEquiv_transportEquiv (A : TauCeti.FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) : (A.transportEquiv e).toLinearEquiv = e := by
  simp only [transportEquiv]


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
end TauCeti.FormalVertexAxioms
