/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.EqToHom

/-!
# Heterogeneous equality of isomorphisms

Isomorphisms with identified endpoints are determined by heterogeneous equality of their
forward morphisms.

In a family of categories, equality of the fibre indices identifies their category structures.
If the endpoints and forward morphisms of two isomorphisms then agree heterogeneously,
their inverses agree in the same way. Equality of the morphism carriers alone does not
identify the category structures.

This applies to hom-categories indexed by pairs of objects of a bicategory. In particular,
it lets a structure-preserving map preserve an inverse comparison once it preserves the
forward comparison and its boundary.
-/

public section

universe w v u

namespace CategoryTheory.Iso

/-- Isomorphisms with equal endpoints are heterogeneously equal when their forward
morphisms are. -/
theorem hext {C : Type*} [Category* C] {X Y X' Y' : C}
    (e : X ≅ Y) (e' : X' ≅ Y') (hX : X = X') (hY : Y = Y')
    (he : HEq e.hom e'.hom) : HEq e e' := by
  subst hX hY
  exact heq_of_eq (Iso.ext (eq_of_heq he))

/-- Appending an equality isomorphism does not change an isomorphism heterogeneously. -/
theorem trans_eqToIso_heq {C : Type*} [Category* C]
    {S T₁ T₂ : C} (hT : T₁ = T₂) (σ : S ≅ T₁) :
    HEq (σ ≪≫ eqToIso hT) σ :=
  Iso.hext _ _ rfl hT.symm (comp_eqToHom_heq σ.hom hT)

/-- Heterogeneous equality of isomorphisms with identified endpoints implies heterogeneous
 equality of their forward morphisms. -/
theorem hom_heq_of_heq {C : Type*} [Category* C]
    {X₁ X₂ Y₁ Y₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {e₁ : X₁ ≅ Y₁} {e₂ : X₂ ≅ Y₂} (he : HEq e₁ e₂) :
    HEq e₁.hom e₂.hom := by
  subst hX hY
  cases eq_of_heq he
  rfl

variable {I : Type u} {D : I → Type v} [∀ i, Category.{w} (D i)]

/-- Heterogeneously equal isomorphisms have heterogeneously equal forward and inverse
morphisms after identifying both their category fibres and their source and target endpoints. -/
theorem components_heq_of_heq {i j : I} {X Y : D i} {X' Y' : D j}
    (hi : i = j) (hX : HEq X X') (hY : HEq Y Y')
    (e : X ≅ Y) (e' : X' ≅ Y') (he : HEq e e') :
    HEq e.hom e'.hom ∧ HEq e.inv e'.inv := by
  subst hi
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq hY
  obtain rfl := eq_of_heq he
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- Inverting isomorphisms preserves heterogeneous equality after identifying their
category fibres and endpoints. -/
theorem inv_heq_of_hom_heq {i j : I} {X Y : D i} {X' Y' : D j}
    (e : X ≅ Y) (e' : X' ≅ Y') (hi : i = j)
    (hX : HEq X X') (hY : HEq Y Y') (he : HEq e.hom e'.hom) : HEq e.inv e'.inv := by
  cases hi
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq hY
  exact heq_of_eq ((Iso.inv_eq_inv e e').2 (eq_of_heq he))

end CategoryTheory.Iso
