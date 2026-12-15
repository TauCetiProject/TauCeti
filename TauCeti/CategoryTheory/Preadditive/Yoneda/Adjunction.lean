/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Additive coyoneda and adjunctions

The Hom group isomorphism of an additive adjunction identifies the two associated covariant
additive Hom functors, in the common morphism universe.

This is the covariant counterpart of Mathlib's `CategoryTheory.Adjunction.compPreadditiveYonedaIso`.
-/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Adjunction

universe v u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D] {L : C ⥤ D} {R : D ⥤ C}

/-- The additive Hom equivalence of an adjunction, natural in the target object. -/
def compPreadditiveCoyonedaIso (adj : L ⊣ R) [L.Additive] (G : C) :
    R ⋙ preadditiveCoyoneda.obj (op G) ≅ preadditiveCoyoneda.obj (op (L.obj G)) :=
  NatIso.ofComponents
    (fun X ↦ AddEquiv.toAddCommGrpIso
      (X := (R ⋙ preadditiveCoyoneda.obj (op G)).obj X)
      (Y := (preadditiveCoyoneda.obj (op (L.obj G))).obj X) (adj.homAddEquiv G X).symm)
    (fun f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun g ↦
      adj.homEquiv_naturality_right_symm g f)

/-- The comparison acts by the inverse adjunction equivalence on Hom groups. -/
@[simp]
theorem compPreadditiveCoyonedaIso_hom_app_apply (adj : L ⊣ R) [L.Additive] (G : C) (X : D)
    (g : G ⟶ R.obj X) :
    DFunLike.coe (F := (G ⟶ R.obj X) →+ (L.obj G ⟶ X))
      ((adj.compPreadditiveCoyonedaIso G).hom.app X).hom g = (adj.homEquiv G X).symm g :=
  (rfl)

end CategoryTheory.Adjunction
