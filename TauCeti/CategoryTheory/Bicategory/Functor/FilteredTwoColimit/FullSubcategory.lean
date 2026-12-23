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

/-- The objects `(j, x)` of the 2-colimit with `x` satisfying `P`. It is exposed because membership
is the property `P` at the stage of the object. -/
@[expose]
def stageProperty : ObjectProperty (FilteredTwoColimit F) :=
  fun X ↦ P.prop (.mk X.stage) X.obj

variable [P.IsClosedUnderMapObj]

/-- The functor from the 2-colimit of the full subcategories to the full subcategory of the
2-colimit. It is exposed because its values on objects are those of the inclusions. -/
@[expose]
noncomputable def toStageProperty :
    FilteredTwoColimit P.fullsubcategory ⥤ (stageProperty P).FullSubcategory :=
  (stageProperty P).lift (map P.ι) fun X ↦ X.obj.property

instance : (toStageProperty P).Faithful :=
  have : (map P.ι).Faithful := faithful_map _ fun j ↦ (P.prop (.mk j)).faithful_ι
  Functor.Faithful.of_comp_iso (G := (stageProperty P).ι) (H := map P.ι) (Iso.refl _)

instance : (toStageProperty P).Full :=
  have : (map P.ι).Full := full_map _ fun j ↦ (P.prop (.mk j)).full_ι
  Functor.Full.of_comp_faithful_iso (G := (stageProperty P).ι) (H := map P.ι) (Iso.refl _)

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
