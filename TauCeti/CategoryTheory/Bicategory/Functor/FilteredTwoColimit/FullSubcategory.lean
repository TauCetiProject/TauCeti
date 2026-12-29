/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Map

/-!
# Full subcategories of a filtered 2-colimit

Let `F` be a pseudofunctor from a filtered category `J` to `Cat`, and let `P` be a property of
objects of the categories `F j` that the transition functors preserve. The full subcategories cut
out by `P` form a pseudofunctor again. This file proves that its 2-colimit is the full subcategory
of the 2-colimit of `F` on the objects `(j, x)` with `x` satisfying `P`.

## Main definitions

* `TauCeti.CategoryTheory.FilteredTwoColimit.stageProperty`: the property `P` on the objects of the
  2-colimit.
* `TauCeti.CategoryTheory.FilteredTwoColimit.fullSubcategory`: the equivalence.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207, 2020, Lecture 7, Remark 7.4.7.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  (P : F.ObjectProperty) [IsFilteredOrEmpty J]

/-- The objects `(j, x)` of the 2-colimit with `x` satisfying `P`. -/
def stageProperty : ObjectProperty (FilteredTwoColimit F) :=
  fun X ↦ P.prop (.mk X.stage) X.obj

/-- An object of the 2-colimit satisfies `stageProperty P` if and only if it satisfies `P` at its
stage. -/
@[simp]
theorem stageProperty_iff (X : FilteredTwoColimit F) :
    stageProperty P X ↔ P.prop (.mk X.stage) X.obj :=
  Iff.rfl

variable [P.IsClosedUnderMapObj]

/-- The functor from the 2-colimit of the full subcategories to the full subcategory of the
2-colimit. It is exposed because the types of its values on morphisms mention its values on
objects. -/
@[expose]
noncomputable def toStageProperty :
    FilteredTwoColimit P.fullsubcategory ⥤ (stageProperty P).FullSubcategory :=
  (stageProperty P).lift (map P.ι) fun X ↦
    (stageProperty_iff P _).2 X.obj.property

/-- The underlying object of a value of `toStageProperty` is the value of the functor induced by
the inclusions. -/
@[simp]
theorem toStageProperty_obj_obj (X : FilteredTwoColimit P.fullsubcategory) :
    ((toStageProperty P).obj X).obj = (map P.ι).obj X :=
  (rfl)

/-- The underlying morphism of a value of `toStageProperty` is the value of the functor induced by
the inclusions. -/
@[simp]
theorem toStageProperty_map_hom {X Y : FilteredTwoColimit P.fullsubcategory} (f : X ⟶ Y) :
    ((toStageProperty P).map f).hom = (map P.ι).map f :=
  (rfl)

/-- On the stage `j`, `toStageProperty` is the stage functor of `F` on the full subcategory. -/
noncomputable def ιCompToStagePropertyIso (j : J) :
    ι P.fullsubcategory j ⋙ toStageProperty P ≅
      (stageProperty P).lift ((P.prop (.mk j)).ι ⋙ ι F j)
        fun x ↦ (stageProperty_iff P _).2 x.property :=
  ((stageProperty P).fullyFaithfulι.whiskeringRight _).preimageIso (ιCompMapIso P.ι j)

/-- The component of `ιCompToStagePropertyIso` at an object is the identity. -/
@[simp]
theorem ιCompToStagePropertyIso_hom_app_hom (j : J) (x : (P.prop (.mk j)).FullSubcategory) :
    ((ιCompToStagePropertyIso P j).hom.app x).hom = 𝟙 ((ι F j).obj x.obj) :=
  ιCompMapIso_hom_app P.ι j x

/-- The inverse component of `ιCompToStagePropertyIso` at an object is the identity. -/
@[simp]
theorem ιCompToStagePropertyIso_inv_app_hom (j : J) (x : (P.prop (.mk j)).FullSubcategory) :
    ((ιCompToStagePropertyIso P j).inv.app x).hom = 𝟙 ((ι F j).obj x.obj) :=
  ιCompMapIso_inv_app P.ι j x

instance : (toStageProperty P).Faithful :=
  have : (map P.ι).Faithful := faithful_map _ fun j ↦ (P.prop (.mk j)).faithful_ι
  inferInstanceAs ((stageProperty P).lift (map P.ι) _).Faithful

instance : (toStageProperty P).Full :=
  have : (map P.ι).Full := full_map _ fun j ↦ (P.prop (.mk j)).full_ι
  inferInstanceAs ((stageProperty P).lift (map P.ι) _).Full

instance : (toStageProperty P).EssSurj where
  mem_essImage Y :=
    ⟨⟨Y.obj.stage, ⟨Y.obj.obj, Y.property⟩⟩, ⟨Iso.refl _⟩⟩

instance : (toStageProperty P).IsEquivalence where

/-- The 2-colimit of the full subcategories cut out by `P` is the full subcategory of the
2-colimit on the objects `(j, x)` with `x` satisfying `P`. -/
noncomputable def fullSubcategory :
    FilteredTwoColimit P.fullsubcategory ≌ (stageProperty P).FullSubcategory :=
  (toStageProperty P).asEquivalence

/-- The functor of `fullSubcategory` is `toStageProperty`. -/
@[simp]
theorem fullSubcategory_functor : (fullSubcategory P).functor = toStageProperty P :=
  (rfl)

end TauCeti.CategoryTheory.FilteredTwoColimit
