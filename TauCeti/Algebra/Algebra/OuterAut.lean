/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Outer automorphisms of an algebra

Conjugation by units gives a normal subgroup `TauCeti.innerAlgAut R A` of the algebra
automorphism group `A ≃ₐ[R] A`. The quotient `TauCeti.OuterAlgAut R A` is the group of outer
algebra automorphisms. In particular, an action whose multiplication law holds only up to inner
conjugation becomes an ordinary action in this quotient, as happens for the endomorphism algebra
in Clifford theory.

The definition requires only `[Add A] [Monoid A] [SMul R A]`, the minimal structure needed for
`A ≃ₐ[R] A` and `Aˣ`. When `R` acts on a semiring `A` compatibly with unit conjugation (in
particular for any `R`-algebra), `TauCeti.innerAlgAut_eq_range_toAlgAut` identifies
`TauCeti.innerAlgAut R A` with the range of Mathlib's
`MulSemiringAction.toAlgAut (ConjAct Aˣ) R A`.
-/

public section

namespace TauCeti

section

variable (R A : Type*) [Add A] [Monoid A] [SMul R A]

/-- The subgroup of algebra automorphisms given by conjugation by units. -/
def innerAlgAut : Subgroup (A ≃ₐ[R] A) where
  carrier := {φ | ∃ u : Aˣ, ∀ x : A, φ x = (u : A) * x * (↑u⁻¹ : A)}
  one_mem' := ⟨1, fun _ ↦ by simp⟩
  mul_mem' := by
    rintro φ ψ ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u * v, fun x ↦ by simp [hu, hv, mul_assoc]⟩
  inv_mem' := by
    rintro φ ⟨u, hu⟩
    refine ⟨u⁻¹, fun x ↦ φ.injective ?_⟩
    rw [AlgEquiv.coe_inv, φ.apply_symm_apply, hu]
    simp [mul_assoc]

variable {R A} in
/-- An algebra automorphism is inner exactly when a unit implements it on every element. -/
theorem mem_innerAlgAut_iff {φ : A ≃ₐ[R] A} :
    φ ∈ innerAlgAut R A ↔
      ∃ u : Aˣ, ∀ x : A, φ x = (u : A) * x * (↑u⁻¹ : A) :=
  Iff.rfl

variable {R A} in
/-- Conjugating an inner algebra automorphism by an algebra automorphism is inner. -/
instance innerAlgAut_normal : (innerAlgAut R A).Normal where
  conj_mem φ hφ ψ := by
    obtain ⟨u, hu⟩ := mem_innerAlgAut_iff.mp hφ
    refine mem_innerAlgAut_iff.mpr ⟨Units.map ψ.toMulEquiv.toMonoidHom u, fun x ↦ ?_⟩
    simp [AlgEquiv.mul_apply, hu]

/-- The group of algebra automorphisms modulo conjugations by units. -/
abbrev OuterAlgAut := (A ≃ₐ[R] A) ⧸ innerAlgAut R A

end

/-- When `R` acts on a semiring `A` compatibly with unit conjugation, the inner algebra
automorphisms are the range of `MulSemiringAction.toAlgAut (ConjAct Aˣ) R A`. -/
theorem innerAlgAut_eq_range_toAlgAut (R A : Type*) [Semiring R] [Semiring A] [Module R A]
    [SMulCommClass (ConjAct Aˣ) R A] :
    innerAlgAut R A = (MulSemiringAction.toAlgAut (ConjAct Aˣ) R A).range := by
  ext φ
  rw [mem_innerAlgAut_iff, MonoidHom.mem_range, ConjAct.toConjAct.surjective.exists]
  exact exists_congr fun u ↦ by
    simp [AlgEquiv.ext_iff, ConjAct.units_smul_def, eq_comm]

end TauCeti
