/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Evaluation of integral group-ring elements at additive characters

An additive character defines an algebra homomorphism from the integral group ring.
Its values on the universal character determine it uniquely. Restricting an algebra
homomorphism to this character and lifting back recovers the original homomorphism.
-/

public section

open Finset

namespace AddChar

/-- Evaluation on a character is the group ring lift of its multiplicative homomorphism. -/
noncomputable def liftAddMonoidAlgebra {A S : Type*} [AddMonoid A] [Ring S]
    (ψ : AddChar A S) : AddMonoidAlgebra ℤ A →ₐ[ℤ] S :=
  AddMonoidAlgebra.lift ℤ S A ψ.toMonoidHom

/-- A basis vector evaluates to its coefficient times the character value. -/
@[simp] theorem liftAddMonoidAlgebra_single {A S : Type*} [AddMonoid A] [Ring S]
    (ψ : AddChar A S) (a : A) (n : ℤ) :
    ψ.liftAddMonoidAlgebra (AddMonoidAlgebra.single a n) = (n : S) * ψ a := by
  rw [liftAddMonoidAlgebra, AddMonoidAlgebra.lift_single, zsmul_eq_mul,
    toMonoidHom_apply, toAdd_ofAdd]

/-- The canonical group-ring generator evaluates to the character value. -/
theorem liftAddMonoidAlgebra_of {A S : Type*} [AddMonoid A] [Ring S]
    (ψ : AddChar A S) (a : Multiplicative A) :
    ψ.liftAddMonoidAlgebra (AddMonoidAlgebra.of ℤ A a) = ψ a.toAdd := by
  rw [liftAddMonoidAlgebra, AddMonoidAlgebra.lift_of, AddChar.toMonoidHom_apply]

/-- Evaluating a group-ring element is the weighted sum of the character values. -/
theorem liftAddMonoidAlgebra_eq_sum {A S : Type*} [AddMonoid A] [Fintype A] [Ring S]
    (ψ : AddChar A S) (u : AddMonoidAlgebra ℤ A) :
    ψ.liftAddMonoidAlgebra u = ∑ x, (u.coeff x : S) * ψ x := by
  rw [liftAddMonoidAlgebra, AddMonoidAlgebra.lift_apply', Finsupp.sum_fintype _ _ (by simp)]
  simp only [algebraMap_int_eq, eq_intCast, AddChar.toMonoidHom_apply, toAdd_ofAdd]

/-- The character taking each group element to its basis vector in the integral group ring. -/
noncomputable def universalChar (A : Type*) [AddMonoid A] :
    AddChar A (AddMonoidAlgebra ℤ A) :=
  AddChar.toMonoidHomEquiv.symm (AddMonoidAlgebra.of ℤ A)

/-- The value of the universal character is the basis element at its argument. -/
theorem universalChar_apply {B : Type*} [AddMonoid B] (a : B) :
    universalChar B a = AddMonoidAlgebra.of ℤ B (Multiplicative.ofAdd a) :=
  AddChar.toMonoidHomEquiv_symm_apply _ _

/-- Evaluating the universal character at a character recovers that character. -/
@[simp] theorem liftAddMonoidAlgebra_universalChar {B S : Type*} [AddMonoid B] [Ring S]
    (ψ : AddChar B S) (a : B) :
    ψ.liftAddMonoidAlgebra (universalChar B a) = ψ a := by
  rw [universalChar_apply, liftAddMonoidAlgebra_of, toAdd_ofAdd]

/-- Character evaluation maps weighted sums of basis elements to weighted character sums. -/
theorem liftAddMonoidAlgebra_sum_intCast_mul_universalChar {ι B S : Type*}
    [AddMonoid B] [Ring S] (ψ : AddChar B S) (s : Finset ι) (w : ι → ℤ) (f : ι → B) :
    ψ.liftAddMonoidAlgebra (∑ i ∈ s, (w i : AddMonoidAlgebra ℤ B) * universalChar B (f i)) =
      ∑ i ∈ s, (w i : S) * ψ (f i) := by
  rw [map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [map_mul, map_intCast, liftAddMonoidAlgebra_universalChar]

/-- Restricting an algebra homomorphism to the universal character and lifting gives it back. -/
@[simp] theorem liftAddMonoidAlgebra_compAddChar_universalChar {A S : Type*}
    [AddMonoid A] [Ring S] (f : AddMonoidAlgebra ℤ A →ₐ[ℤ] S) :
    ((f : AddMonoidAlgebra ℤ A →* S).compAddChar (universalChar A)).liftAddMonoidAlgebra = f :=
  (AddMonoidAlgebra.lift_unique' f).symm

end AddChar

/-- Algebra homomorphisms from the integral group ring agree if they agree on the
universal character. -/
theorem AddMonoidAlgebra.algHom_ext_universalChar {A S : Type*} [AddMonoid A] [Ring S]
    {f g : AddMonoidAlgebra ℤ A →ₐ[ℤ] S}
    (h : ∀ a, f (AddChar.universalChar A a) = g (AddChar.universalChar A a)) : f = g := by
  have he : (f : AddMonoidAlgebra ℤ A →* S).compAddChar (AddChar.universalChar A) =
      (g : AddMonoidAlgebra ℤ A →* S).compAddChar (AddChar.universalChar A) := AddChar.ext _ _ h
  simpa only [AddChar.liftAddMonoidAlgebra_compAddChar_universalChar] using
    congrArg AddChar.liftAddMonoidAlgebra he
