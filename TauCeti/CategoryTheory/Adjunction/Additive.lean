/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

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

For adjunctions from abelian groups, the image of the lifted integers corepresents the right
adjoint after lifting its values from universe `w` to target Hom universe `max v w`. This
comparison is adapted from
Paul-Lez/HodgeConjecture, commit 2ead713179628a3c738197d5996f51c8a9c886ac,
HodgeConjecture/Definitions/AlgebraicGeometry/Cohomology/GlobalSections.lean.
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

namespace CategoryTheory.Adjunction

open Opposite

universe w v d

variable {D : Type d} [Category.{max v w} D] [Preadditive D]
  {L : AddCommGrpCat.{w} ⥤ D} {R : D ⥤ AddCommGrpCat.{w}}
  (adj : L ⊣ R)

/-- For an adjunction from abelian groups, the image of the integers corepresents
the right adjoint, with a universe lift matching the target morphisms. -/
def preadditiveCoyonedaObjULiftIntIso :
    preadditiveCoyoneda.obj
        (op (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) ≅
      R ⋙ AddCommGrpCat.uliftFunctor.{v} := by
  let : L.IsLeftAdjoint := adj.isLeftAdjoint
  let : Limits.PreservesBinaryBiproducts L :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts L
  let : L.Additive := L.additive_of_preservesBinaryBiproducts
  let I := adj.compPreadditiveYonedaIso
  let e (F : D) : (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F) ≃+ ULift.{v} (R.obj F) :=
    AddEquiv.ulift.symm.trans
      ((CategoryTheory.Iso.addCommGroupIsoToAddEquiv
        ((I.app F).symm.app (op (AddCommGrpCat.of (ULift.{w} ℤ))))).trans
          (AddEquiv.ulift.trans
            ((AddCommGrpCat.uliftZMultiplesAddEquiv _).trans AddEquiv.ulift.symm)))
  exact NatIso.ofComponents (fun F ↦ (e F).toAddCommGrpIso)
    (fun f ↦ by
      apply AddCommGrpCat.hom_ext
      ext g
      apply ULift.ext
      -- Naturality of I.inv says the adjoint of g ≫ f is the adjoint of g followed by
      -- R.map f. The integer-multiples equivalence evaluates those morphisms at one and
      -- converts that equation to the required pointwise equality.
      have hnat := congrArg (fun k ↦ k (ULift.up g))
        (NatTrans.congr_app (I.inv.naturality f)
          (op (AddCommGrpCat.of (ULift.{w} ℤ))))
      exact (congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _)
        (congrArg ULift.down hnat)).trans
        (AddCommGrpCat.uliftZMultiplesAddEquiv_comp _ _))

/-- The comparison evaluates the adjoint morphism of abelian groups at the integer one. -/
@[simp]
lemma preadditiveCoyonedaObjULiftIntIso_hom_app_apply
    (F : D)
    (f : L.obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F) :
    DFunLike.coe
      (F := (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F) →+
        ULift.{v} (R.obj F))
      ((preadditiveCoyonedaObjULiftIntIso adj).hom.app F).hom f =
      ULift.up ((adj.homEquiv _ _ f) (ULift.up 1)) := by
  exact congrArg ULift.up (AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq _)

/-- The inverse comparison takes an element to its adjoint morphism. -/
@[simp]
lemma preadditiveCoyonedaObjULiftIntIso_inv_app_apply
    (F : D)
    (s : ULift.{v} (R.obj F)) :
    DFunLike.coe
      (F := ULift.{v} (R.obj F) →+
        (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F))
      ((preadditiveCoyonedaObjULiftIntIso adj).inv.app F).hom s =
      (adj.homEquiv _ _).symm
        ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm s.down) := by
  rfl

end CategoryTheory.Adjunction
