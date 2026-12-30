/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Adjoint functors between preadditive categories are additive

A right adjoint between preadditive categories preserves binary products and zero morphisms, so
it is additive as soon as its source has binary products. Dually, a left adjoint is additive as
soon as its source has binary coproducts. Mathlib records this fact only for the functor of a
`MoritaEquivalence`; this file records it for every right adjoint, as an instance, and for every
left adjoint, as a theorem. In particular the instance applies to every functor that is an
equivalence, through Mathlib's `CategoryTheory.Functor.isRightAdjoint_of_isEquivalence`, and so to
both directions `e.functor` and `e.inverse` of an equivalence `e`. This makes the Grothendieck
groups of module categories and the Cartan map functorial along equivalences of module categories,
and lets finite biproducts be transported along them, as in the Krull-Schmidt theorem for quiver
representations.

Some hypothesis on the source is needed: an equivalence between one-object preadditive categories
is an isomorphism of the multiplicative monoids of their endomorphism rings, which need not be
additive.

## Additive coyoneda

For an additive adjunction `L ⊣ R` between preadditive categories with the same morphism
universe, the additive Hom equivalence identifies `R ⋙ preadditiveCoyoneda.obj (op G)` with
`preadditiveCoyoneda.obj (op (L.obj G))`, naturally in the target object. This is the covariant,
single-object counterpart of Mathlib's `CategoryTheory.Adjunction.compPreadditiveYonedaIso`.
-/

public section

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A right adjoint between preadditive categories is additive, provided its source has binary
products. -/
instance additive_of_isRightAdjoint [Preadditive C] [Preadditive D] [HasBinaryProducts C]
    (F : C ⥤ D) [F.IsRightAdjoint] : F.Additive :=
  F.additive_of_preserves_binary_products

/-- A left adjoint between preadditive categories is additive, provided its source has binary
coproducts. This is not an instance: together with `additive_of_isRightAdjoint` it makes some
searches for `Functor.Additive` on categories of sheaves time out. -/
theorem additive_of_isLeftAdjoint [Preadditive C] [Preadditive D] [HasBinaryCoproducts C]
    (F : C ⥤ D) [F.IsLeftAdjoint] : F.Additive :=
  have : HasBinaryBiproducts C := .of_hasBinaryCoproducts
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  F.additive_of_preservesBinaryBiproducts

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open Opposite

universe v u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D] {L : C ⥤ D} {R : D ⥤ C}

/-- The additive Hom equivalence of an adjunction, natural in the target object: additive Hom
from `G` composed with the right adjoint is additive Hom from `L.obj G`. -/
def compPreadditiveCoyonedaObjIso (adj : L ⊣ R) [L.Additive] (G : C) :
    R ⋙ preadditiveCoyoneda.obj (op G) ≅ preadditiveCoyoneda.obj (op (L.obj G)) :=
  NatIso.ofComponents
    (fun X ↦ AddEquiv.toAddCommGrpIso
      (X := (R ⋙ preadditiveCoyoneda.obj (op G)).obj X)
      (Y := (preadditiveCoyoneda.obj (op (L.obj G))).obj X) (adj.homAddEquiv G X).symm)
    (fun f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun g ↦
      adj.homEquiv_naturality_right_symm g f)

/-- The comparison acts by the inverse adjunction equivalence on Hom groups. -/
@[simp]
theorem compPreadditiveCoyonedaObjIso_hom_app_apply (adj : L ⊣ R) [L.Additive] (G : C) (X : D)
    (g : G ⟶ R.obj X) :
    DFunLike.coe (F := (G ⟶ R.obj X) →+ (L.obj G ⟶ X))
      ((adj.compPreadditiveCoyonedaObjIso G).hom.app X).hom g = (adj.homEquiv G X).symm g :=
  (rfl)

/-- The inverse comparison acts by the adjunction equivalence on Hom groups. -/
@[simp]
theorem compPreadditiveCoyonedaObjIso_inv_app_apply (adj : L ⊣ R) [L.Additive] (G : C) (X : D)
    (f : L.obj G ⟶ X) :
    DFunLike.coe (F := (L.obj G ⟶ X) →+ (G ⟶ R.obj X))
      ((adj.compPreadditiveCoyonedaObjIso G).inv.app X).hom f = adj.homEquiv G X f :=
  (rfl)

end CategoryTheory.Adjunction
