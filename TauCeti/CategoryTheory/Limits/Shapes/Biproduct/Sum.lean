/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Finite biproducts and finite sums

Two ways in which a finite biproduct turns into a finite sum. In a preadditive category, an
isomorphism `X ≅ ⨁ f` writes the identity of `X` as the sum of the composites through the
summands. In a category with zero morphisms and finite biproducts, a function on objects with
values in an additive commutative monoid which is invariant under isomorphism, vanishes on zero
objects and is additive on binary biproducts takes `⨁ f` to the sum of its values on the summands.
Lengths, multiplicities of simple constituents and additive invariants are such functions.

## Main results

* `CategoryTheory.Iso.sum_comp_eq_id_of_biproduct`
* `TauCeti.apply_biproduct_eq_sum`
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe w v u

/-- An isomorphism with a finite biproduct decomposes the identity as the sum of the composites
through the summands. -/
theorem _root_.CategoryTheory.Iso.sum_comp_eq_id_of_biproduct {C : Type u} [Category.{v} C]
    [Preadditive C] {J : Type w} [Fintype J] {f : J → C} [HasBiproduct f] {X : C} (e : X ≅ ⨁ f) :
    ∑ j, (e.hom ≫ biproduct.π f j) ≫ biproduct.ι f j ≫ e.inv = 𝟙 X :=
  calc ∑ j, (e.hom ≫ biproduct.π f j) ≫ biproduct.ι f j ≫ e.inv
      = e.hom ≫ (∑ j, biproduct.π f j ≫ biproduct.ι f j) ≫ e.inv := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = 𝟙 X := by rw [biproduct.total, Category.id_comp, e.hom_inv_id]

/-- A function on objects which is invariant under isomorphism, vanishes on zero objects and is
additive on binary biproducts is additive on finite biproducts.

The category must have finite biproducts, not only the biproduct of the family: among the vector
spaces of dimension `0`, `1` and `3`, the function with values `0`, `1` and `0` is additive on
every binary biproduct that exists, but not on the biproduct of three lines. -/
theorem apply_biproduct_eq_sum {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasFiniteBiproducts C] {M : Type*} [AddCommMonoid M] (φ : C → M)
    (map_iso : ∀ ⦃X Y : C⦄, (X ≅ Y) → φ X = φ Y) (map_zero : ∀ ⦃X : C⦄, IsZero X → φ X = 0)
    (map_biprod : ∀ (X Y : C) [HasBinaryBiproduct X Y], φ (X ⊞ Y) = φ X + φ Y) {J : Type w}
    [Fintype J] (f : J → C) :
    φ (⨁ f) = ∑ j, φ (f j) := by
  classical
  have := hasBinaryBiproducts_of_finite_biproducts C
  refine Fintype.induction_empty_option
    (P := fun J _ ↦ ∀ f : J → C, φ (⨁ f) = ∑ j, φ (f j)) ?_ ?_ ?_ J f
  · intro α β _ e ih f
    let : Fintype α := .ofEquiv β e.symm
    rw [← map_iso (biproduct.whiskerEquiv (f := f ∘ e) (g := f) e fun _ ↦ Iso.refl _), ih]
    exact e.sum_comp fun b ↦ φ (f b)
  · intro f
    simp [map_zero (isZero_biproduct_of_isEmpty f)]
  · intro α _ ih f
    rw [map_iso (biproductOptionIso f), map_biprod, ih, Fintype.sum_option]

end TauCeti
