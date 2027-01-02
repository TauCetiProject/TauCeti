/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Homomorphisms of monoid objects out of a quotient

Let `f : M ⟶ N` be a homomorphism of monoid objects whose tensor square `f ⊗ₘ f` is an
epimorphism. A morphism `g : N ⟶ P` of the underlying objects is a homomorphism as soon as `f ≫ g`
is (`TauCeti.isMonHom_of_epi_tensorHom_of_comp`). This is the counterpart for epimorphisms of
`TauCeti.isMonHom_of_comp_mono`. It applies to the morphism that a homomorphism induces on a
quotient.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u v

/-- A morphism `g` of monoid objects is a homomorphism if its composite with a homomorphism `f` into
its source is one and the tensor square of `f` is an epimorphism. -/
theorem isMonHom_of_epi_tensorHom_of_comp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {M N P : C} [MonObj M] [MonObj N] [MonObj P] (f : M ⟶ N) (g : N ⟶ P) [Epi (f ⊗ₘ f)]
    [IsMonHom f] [IsMonHom (f ≫ g)] : IsMonHom g where
  one_hom := by rw [← IsMonHom.one_hom f, Category.assoc, IsMonHom.one_hom (f ≫ g)]
  mul_hom := (cancel_epi (f ⊗ₘ f)).1 (by
    rw [← IsMonHom.mul_hom_assoc, IsMonHom.mul_hom (f ≫ g), tensorHom_comp_tensorHom_assoc])

end TauCeti
