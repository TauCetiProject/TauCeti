/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Cancelling a strong transformation against its inverse

A strong transformation `ψ` into `Cat` whose components are equivalences has an inverse,
`ψ.equivalenceOfIsEquivalence.inv`. This file gives the isomorphisms which cancel `ψ` against it in
a composite with a further strong transformation, stated for `ψ` itself.

## Main declarations

* `CategoryTheory.Pseudofunctor.StrongTrans.compCompInvIso`: `(φ ≫ ψ) ≫ ψ⁻¹ ≅ φ`.
* `CategoryTheory.Pseudofunctor.StrongTrans.invCompCompIso`: `ψ⁻¹ ≫ ψ ≫ φ ≅ φ`.

The lemmas `compCompInvIso_hom`, `compCompInvIso_inv`, `invCompCompIso_hom` and
`invCompCompIso_inv` express them through the unit and the counit.
-/

public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

universe w v

variable {B : Type*} [Bicategory B] {F G H : B ⥤ᵖ Cat.{v, w}}

-- The unit and the counit concern `ψ.equivalenceOfIsEquivalence.hom`, which is `ψ` by definition
-- (`equivalenceOfIsEquivalence_hom`). Both definitions below use this.

/-- Composing with `ψ` and then with its inverse does not change `φ`, up to isomorphism. -/
noncomputable def compCompInvIso (φ : F ⟶ G) (ψ : G ⟶ H)
    [∀ a, (ψ.app a).toFunctor.IsEquivalence] :
    (φ ≫ ψ) ≫ ψ.equivalenceOfIsEquivalence.inv ≅ φ :=
  α_ _ _ _ ≪≫ whiskerLeftIso φ ψ.equivalenceOfIsEquivalence.unit.symm ≪≫ ρ_ φ

/-- The forward isomorphism of `compCompInvIso` is given by the inverse of the unit. -/
lemma compCompInvIso_hom (φ : F ⟶ G) (ψ : G ⟶ H) [∀ a, (ψ.app a).toFunctor.IsEquivalence] :
    (compCompInvIso φ ψ).hom =
      (α_ φ ψ _).hom ≫ φ ◁ ψ.equivalenceOfIsEquivalence.unit.inv ≫ (ρ_ φ).hom :=
  (rfl)

/-- The inverse isomorphism of `compCompInvIso` is given by the unit. -/
lemma compCompInvIso_inv (φ : F ⟶ G) (ψ : G ⟶ H) [∀ a, (ψ.app a).toFunctor.IsEquivalence] :
    (compCompInvIso φ ψ).inv =
      (ρ_ φ).inv ≫ φ ◁ ψ.equivalenceOfIsEquivalence.unit.hom ≫ (α_ φ ψ _).inv :=
  Category.assoc _ _ _

/-- Composing the inverse of `ψ` with `ψ` and then with `φ` gives `φ`, up to isomorphism. -/
noncomputable def invCompCompIso (ψ : F ⟶ G) [∀ a, (ψ.app a).toFunctor.IsEquivalence]
    (φ : G ⟶ H) : ψ.equivalenceOfIsEquivalence.inv ≫ ψ ≫ φ ≅ φ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ψ.equivalenceOfIsEquivalence.counit φ ≪≫ λ_ φ

/-- The forward isomorphism of `invCompCompIso` is given by the counit. -/
lemma invCompCompIso_hom (ψ : F ⟶ G) [∀ a, (ψ.app a).toFunctor.IsEquivalence] (φ : G ⟶ H) :
    (invCompCompIso ψ φ).hom =
      (α_ _ ψ φ).inv ≫ ψ.equivalenceOfIsEquivalence.counit.hom ▷ φ ≫ (λ_ φ).hom :=
  (rfl)

/-- The inverse isomorphism of `invCompCompIso` is given by the inverse of the counit. -/
lemma invCompCompIso_inv (ψ : F ⟶ G) [∀ a, (ψ.app a).toFunctor.IsEquivalence] (φ : G ⟶ H) :
    (invCompCompIso ψ φ).inv =
      (λ_ φ).inv ≫ ψ.equivalenceOfIsEquivalence.counit.inv ▷ φ ≫ (α_ _ ψ φ).hom :=
  Category.assoc _ _ _

end CategoryTheory.Pseudofunctor.StrongTrans
