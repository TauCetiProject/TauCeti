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

/-- Composing the inverse of `ψ` with `ψ` and then with `φ` gives `φ`, up to isomorphism. -/
noncomputable def invCompCompIso (ψ : F ⟶ G) [∀ a, (ψ.app a).toFunctor.IsEquivalence]
    (φ : G ⟶ H) : ψ.equivalenceOfIsEquivalence.inv ≫ ψ ≫ φ ≅ φ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ψ.equivalenceOfIsEquivalence.counit φ ≪≫ λ_ φ

end CategoryTheory.Pseudofunctor.StrongTrans
