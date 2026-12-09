/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Analysis.Fourier.FiniteAbelian.UniformDistance

/-!
# Evaluation of integral group-ring elements at characters

Fourier inversion shows that complex characters separate elements of the integral group ring
of a finite abelian group. Evaluation of the universal character specializes a group-ring
identity to a character with values in any ring.
-/

public section

open Finset

namespace TauCeti

/-- Evaluation on a character is the group ring lift of its multiplicative homomorphism. -/
noncomputable def characterEval {A S : Type*} [AddMonoid A] [Ring S]
    (ψ : AddChar A S) : AddMonoidAlgebra ℤ A →ₐ[ℤ] S :=
  AddMonoidAlgebra.lift ℤ S A ψ.toMonoidHom

/-- Evaluating a group-ring element is the weighted sum of the character values. -/
theorem characterEval_eq_sum {A : Type*} [AddMonoid A] [Fintype A]
    (ψ : AddChar A ℂ) (u : AddMonoidAlgebra ℤ A) :
    characterEval ψ u = ∑ x, (u.coeff x : ℂ) * ψ x := by
  rw [characterEval, AddMonoidAlgebra.lift_apply', Finsupp.sum_fintype _ _ (by simp)]
  simp only [algebraMap_int_eq, eq_intCast, AddChar.toMonoidHom_apply, toAdd_ofAdd]

/-- Fourier inversion separates the integral coefficients of two group ring elements. -/
theorem groupRing_eq_iff_characterEval_eq {A : Type*} [AddCommGroup A] [Finite A]
    {u v : AddMonoidAlgebra ℤ A} :
    u = v ↔ ∀ ψ : AddChar A ℂ, characterEval ψ u = characterEval ψ v := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    classical
    let := Fintype.ofFinite A
    ext x
    apply Int.cast_injective (α := ℂ)
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card A : ℂ) ≠ 0)
    rw [card_mul_eq_sum_addChar (fun t ↦ (u.coeff t : ℂ)),
      card_mul_eq_sum_addChar (fun t ↦ (v.coeff t : ℂ))]
    simp_rw [← characterEval_eq_sum, h]

/-- The character taking each group element to its basis vector in the integral group ring. -/
noncomputable def universalChar (A : Type*) [AddMonoid A] :
    AddChar A (AddMonoidAlgebra ℤ A) :=
  AddChar.toMonoidHomEquiv.symm (AddMonoidAlgebra.of ℤ A)

/-- The value of the universal character is the basis element at its argument. -/
@[simp] theorem universalChar_apply {B : Type*} [AddMonoid B] (a : B) :
    universalChar B a = AddMonoidAlgebra.of ℤ B (Multiplicative.ofAdd a) :=
  AddChar.toMonoidHomEquiv_symm_apply _ _

/-- Evaluating the universal character at a character recovers that character. -/
@[simp↓] theorem characterEval_universalChar {B S : Type*} [AddMonoid B] [Ring S]
    (ψ : AddChar B S) (a : B) :
    characterEval ψ (universalChar B a) = ψ a := by
  rw [universalChar_apply, characterEval, AddMonoidAlgebra.lift_of, AddChar.toMonoidHom_apply,
    toAdd_ofAdd]

/-- Character evaluation maps weighted sums of basis elements to weighted character sums. -/
theorem characterEval_weighted_sum {ι B S : Type*} [AddMonoid B] [Ring S]
    (ψ : AddChar B S)
    (s : Finset ι) (w : ι → ℤ) (f : ι → B) :
    characterEval ψ (∑ i ∈ s, (w i : AddMonoidAlgebra ℤ B) * universalChar B (f i)) =
      ∑ i ∈ s, (w i : S) * ψ (f i) := by
  rw [map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [map_mul, map_intCast, characterEval_universalChar]

end TauCeti
