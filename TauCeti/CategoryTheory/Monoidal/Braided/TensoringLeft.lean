/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.End
import TauCeti.CategoryTheory.Monoidal.Braided.Basic

/-!
# Left tensoring as a monoidal functor

A braiding gives a natural isomorphism between left and right tensoring. Transporting
the right-tensoring structure makes left tensoring monoidal for endofunctor composition.
Composing with a monoidal representation-bundle functor gives the underlying action
by tensoring with the associated bundles.

The braiding also lets left tensoring pass right tensoring: tensoring with `A` on the right and then
with `B` on the left is tensoring with `B ⊗ A` on the right.

## Main results

* `CategoryTheory.MonoidalCategory.tensoringLeftMonoidal`: Left tensoring is monoidal.
* `CategoryTheory.MonoidalCategory.tensoringLeft_ε`: The unit map is the inverse left unitor.
* `CategoryTheory.MonoidalCategory.tensoringLeft_η`: The inverse unit map is the left unitor.
* `CategoryTheory.MonoidalCategory.tensoringLeft_μ`: The tensor map is given componentwise.
* `CategoryTheory.MonoidalCategory.tensoringLeft_δ`: The inverse tensor map is given componentwise.
* `CategoryTheory.MonoidalCategory.tensorRightCompTensorLeftIso`: The natural isomorphism
  `B ⊗ (M ⊗ A) ≅ M ⊗ (B ⊗ A)`.

## References

* Mathlib's `Mathlib.CategoryTheory.Monoidal.End` gives the right tensoring construction.
-/

public section

namespace CategoryTheory.MonoidalCategory

open BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] endofunctorMonoidalCategory

universe v u

/-- Left tensoring in a braided monoidal category is monoidal for composition of endofunctors. -/
instance tensoringLeftMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : (tensoringLeft C).Monoidal :=
  Functor.Monoidal.transport (curriedBraidingNatIso C).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The unit map for left tensoring is the inverse left unitor natural transformation. -/
@[simp] lemma tensoringLeft_ε :
    ε (tensoringLeft C) = (leftUnitorNatIso C).inv := by
  ext Z
  calc
    _ = (ρ_ Z).inv ≫ (β_ (𝟙_ C) Z).inv :=
      congr_app (Functor.Monoidal.transport_ε (curriedBraidingNatIso C).symm) Z
    _ = _ := by
      rw [← leftUnitor_inv_braiding Z, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl

/-- The inverse unit map for left tensoring is the left unitor natural transformation. -/
@[simp] lemma tensoringLeft_η :
    η (tensoringLeft C) = (leftUnitorNatIso C).hom := by
  ext Z
  calc
    _ = (β_ (𝟙_ C) Z).hom ≫ (ρ_ Z).hom :=
      congr_app (Functor.Monoidal.transport_η (curriedBraidingNatIso C).symm) Z
    _ = _ := braiding_rightUnitor Z

/-- The tensor map for left tensoring, expressed using the associator and braiding. -/
@[simp] lemma tensoringLeft_μ (X Y Z : C) :
    (μ (tensoringLeft C) X Y).app Z =
      ((β_ Y (X ⊗ Z)).hom ≫ (β_ X Z).hom ▷ Y) ≫
        (α_ Z X Y).hom ≫ (β_ (X ⊗ Y) Z).inv := by
  simpa only [NatTrans.comp_app, endofunctorMonoidalCategory_tensorMap_app] using!
    congr_app (Functor.Monoidal.transport_μ (curriedBraidingNatIso C).symm X Y) Z

/-- The inverse tensor map for left tensoring, expressed using the associator and braiding. -/
@[simp] lemma tensoringLeft_δ (X Y Z : C) :
    (δ (tensoringLeft C) X Y).app Z =
      (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv ≫
        (β_ Y (Z ⊗ X)).inv ≫ Y ◁ (β_ X Z).inv := by
  simpa only [NatTrans.comp_app, endofunctorMonoidalCategory_tensorMap_app] using!
    congr_app (Functor.Monoidal.transport_δ (curriedBraidingNatIso C).symm X Y) Z

/-- The natural isomorphism `B ⊗ (M ⊗ A) ≅ M ⊗ (B ⊗ A)` in `M`, crossing `B` past `M`. -/
def tensorRightCompTensorLeftIso (A B : C) :
    tensorRight A ⋙ tensorLeft B ≅ tensorRight (B ⊗ A) :=
  NatIso.ofComponents (fun M ↦ (α_ B M A).symm ≪≫ whiskerRightIso (β_ B M) A ≪≫ α_ M B A)
    fun f ↦ by
      simpa using
        TauCeti.whiskerLeft_tensorHom_comp_associator_inv_braiding_associator_hom B f (𝟙 A)

/-- The components of `tensorRightCompTensorLeftIso` braid `B` past `M`. -/
@[simp] lemma tensorRightCompTensorLeftIso_hom_app (A B M : C) :
    (tensorRightCompTensorLeftIso A B).hom.app M =
      (α_ B M A).inv ≫ (β_ B M).hom ▷ A ≫ (α_ M B A).hom := by
  simp [tensorRightCompTensorLeftIso]

/-- The inverse components of `tensorRightCompTensorLeftIso` braid `M` back past `B`. -/
@[simp] lemma tensorRightCompTensorLeftIso_inv_app (A B M : C) :
    (tensorRightCompTensorLeftIso A B).inv.app M =
      (α_ M B A).inv ≫ (β_ B M).inv ▷ A ≫ (α_ B M A).hom := by
  simp [tensorRightCompTensorLeftIso]

end CategoryTheory.MonoidalCategory
