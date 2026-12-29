/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.ColimitType
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit

/-!
# Morphisms of a filtered 2-colimit as a colimit over cospans

Let `F` be a pseudofunctor from a filtered category `J` to `Cat`, and let `X`, `Y` be objects of
its 2-colimit. A cospan under the stages of `X` and `Y` is an object of the category
`StructuredArrow (X.stage, Y.stage) (Functor.diag J)`. The morphisms between the images of `X` and
`Y` at the tip of a cospan form a functor on this category, and this file identifies its colimit
with the type of morphisms `X ⟶ Y`.

## Main definitions

* `TauCeti.CategoryTheory.FilteredTwoColimit.homDiagram`: the functor on cospans.
* `TauCeti.CategoryTheory.FilteredTwoColimit.homEquiv`: the bijection between `X ⟶ Y` and the
  colimit of `homDiagram X Y`.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207, 2020, Lecture 7, Remark 7.4.7.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  (X Y : FilteredTwoColimit F)

/-- The diagram of sets whose colimit is the set of morphisms `X ⟶ Y` of the 2-colimit: a cospan
`a : X.stage ⟶ k`, `b : Y.stage ⟶ k` goes to the morphisms between the images of `X` and `Y` in
`F k`. It is exposed because the types of its values are these sets of morphisms. -/
@[expose]
def homDiagram : StructuredArrow (X.stage, Y.stage) (Functor.diag J) ⥤ Type v' where
  obj s := (F.map s.hom.1.toLoc).toFunctor.obj X.obj ⟶ (F.map s.hom.2.toLoc).toFunctor.obj Y.obj
  map {s t} f := TypeCat.ofHom fun φ ↦ pushHom φ f.right t.hom.1 t.hom.2
    (congrArg Prod.fst (StructuredArrow.w f)) (congrArg Prod.snd (StructuredArrow.w f))
  map_id s := by
    ext φ
    exact pushHom_id φ
  map_comp f g := by
    ext φ
    exact (pushHom_pushHom φ _ _ _ _ _ _ _ _ _ _).symm

/-- `homDiagram` acts on a morphism of cospans by pushing forward along its map of tips. -/
theorem homDiagram_map_apply {s t : StructuredArrow (X.stage, Y.stage) (Functor.diag J)}
    (f : s ⟶ t)
    (φ : (F.map s.hom.1.toLoc).toFunctor.obj X.obj ⟶ (F.map s.hom.2.toLoc).toFunctor.obj Y.obj) :
    (homDiagram X Y).map f φ = pushHom φ f.right t.hom.1 t.hom.2
      (congrArg Prod.fst (StructuredArrow.w f)) (congrArg Prod.snd (StructuredArrow.w f)) :=
  (rfl)

variable [IsFilteredOrEmpty J]

/-- The morphisms at the stages, as a cocone on `homDiagram X Y` with point `X ⟶ Y`. -/
private def homCocone : (homDiagram X Y).CoconeTypes where
  pt := X ⟶ Y
  ι s φ := homMk s.hom.1 s.hom.2 φ
  ι_naturality _ := funext fun φ ↦ homMk_pushHom φ _ _ _ _ _

/-- The morphisms `X ⟶ Y` of the 2-colimit are the colimit, over the cospans under the stages of
`X` and `Y`, of the morphisms at the tip of the cospan. -/
noncomputable def homEquiv : (X ⟶ Y) ≃ (homDiagram X Y).ColimitType where
  toFun := liftHom
    (fun _ a b φ ↦ (homDiagram X Y).ιColimitType (StructuredArrow.mk (Y := _) ((a, b) :
      (X.stage, Y.stage) ⟶ (Functor.diag J).obj _)) φ)
    (fun _ _ a b φ c ac bc ha hb ↦ (homDiagram X Y).ιColimitType_map
      (j := StructuredArrow.mk (Y := _) ((a, b) : (X.stage, Y.stage) ⟶ (Functor.diag J).obj _))
      (j' := StructuredArrow.mk (Y := _) ((ac, bc) :
        (X.stage, Y.stage) ⟶ (Functor.diag J).obj _))
      (StructuredArrow.homMk c (Prod.ext ha hb)) φ)
  invFun := (homDiagram X Y).descColimitType (homCocone X Y)
  left_inv f := by
    induction f using hom_induction_on with
    | h a b φ =>
      exact (congrArg ((homDiagram X Y).descColimitType (homCocone X Y))
        (liftHom_homMk _ _ a b φ)).trans (Functor.descColimitType_ιColimitType_apply _ _ _ _)
  right_inv x := by
    obtain ⟨s, φ, rfl⟩ := (homDiagram X Y).ιColimitType_jointly_surjective x
    exact (congrArg _ (Functor.descColimitType_ιColimitType_apply _ _ s φ)).trans
      (liftHom_homMk _ _ _ _ _)

variable {X Y}

/-- `homEquiv` sends a morphism given at a stage to its class in the colimit. -/
@[simp]
theorem homEquiv_homMk {k : J} (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) :
    homEquiv X Y (homMk a b φ) = (homDiagram X Y).ιColimitType (StructuredArrow.mk (Y := k)
      ((a, b) : (X.stage, Y.stage) ⟶ (Functor.diag J).obj _)) φ :=
  liftHom_homMk _ _ _ _ _

/-- The inverse of `homEquiv` sends the class of a morphism at the tip of a cospan to the morphism
of the 2-colimit that it gives. -/
@[simp]
theorem homEquiv_symm_ιColimitType (s : StructuredArrow (X.stage, Y.stage) (Functor.diag J))
    (φ : (F.map s.hom.1.toLoc).toFunctor.obj X.obj ⟶ (F.map s.hom.2.toLoc).toFunctor.obj Y.obj) :
    (homEquiv X Y).symm ((homDiagram X Y).ιColimitType s φ) = homMk s.hom.1 s.hom.2 φ :=
  Functor.descColimitType_ιColimitType_apply _ (homCocone X Y) s φ

end TauCeti.CategoryTheory.FilteredTwoColimit
