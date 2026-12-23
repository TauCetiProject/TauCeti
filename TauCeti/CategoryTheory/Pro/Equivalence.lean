/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Basic
public import TauCeti.CategoryTheory.Limits.Indization.Equivalence
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Enlarging the universe of the index categories of pro-objects

The pro-category `TauCeti.Pro C` of a category `C` with morphisms in `Type v` is formed from
cofiltered diagrams indexed by small categories in `Type v`. To allow index categories in a larger
universe one passes to a category with larger morphism types: for `C : Type u` with
`Category.{v} C`, the pro-objects of `ULiftHom.{w} C` are the pro-objects of `C` indexed by
categories in `Type (max v w)`. This file compares such pro-categories.

An equivalence `e : C ≌ C'` with a category `C'` whose morphisms lie in `Type (max v w)` induces
a functor `e.mapPro : Pro C ⥤ Pro C'`, the opposite of `e.op.mapInd`. It is fully faithful
(`CategoryTheory.Equivalence.fullyFaithfulMapPro`), sends constant pro-objects to constant
pro-objects (`CategoryTheory.Equivalence.constCompMapProIso`), preserves cofiltered limits indexed
by small categories in `Type v`, and is computed levelwise: the pro-object presented by a small
cofiltered diagram `F : I ⥤ C` goes to the pro-object presented by the diagram
`AsSmall.down ⋙ F ⋙ e.functor` indexed by `AsSmall I`
(`CategoryTheory.Equivalence.limCompMapProIso`), compatibly with the stage projections
(`CategoryTheory.Equivalence.limCompMapProIso_hom_app_π`).

For the identity-on-objects equivalence `ULiftHom.{w} C ≌ ULiftHom.{max w w'} C`, this is the
fully faithful embedding `TauCeti.Pro.uliftIndex` of pro-objects of `C` indexed in
`Type (max v w)` among those indexed in `Type (max v w w')`. For instance, pro-simplicial sets of
universe `u` indexed by categories in `Type (u + 1)` embed fully faithfully among those indexed in
any larger universe.

## Main definitions

* `CategoryTheory.Equivalence.mapPro e`: the functor `Pro C ⥤ Pro C'` induced by `e : C ≌ C'`.
* `CategoryTheory.Equivalence.fullyFaithfulMapPro e`: `e.mapPro` is fully faithful.
* `CategoryTheory.Equivalence.constCompMapProIso e`: `Pro.const ⋙ e.mapPro ≅ e.functor ⋙ Pro.const`.
* `CategoryTheory.Equivalence.limCompMapProIso e`: the levelwise description of `e.mapPro`.
* `TauCeti.Pro.uliftIndex C`: the functor `Pro (ULiftHom.{w} C) ⥤ Pro (ULiftHom.{max w w'} C)`,
  with `TauCeti.Pro.uliftIndex.fullyFaithful`, `TauCeti.Pro.constCompUliftIndexIso` and
  `TauCeti.Pro.limCompUliftIndexIso`.

## References

* M. Artin and B. Mazur, *Étale homotopy*, Lecture Notes in Math. 100, Appendix, §1.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, §6.1, by duality.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti

universe w w' v u u'

namespace CategoryTheory.Equivalence

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{max v w} C'] (e : C ≌ C')

/-- The functor `Pro C ⥤ Pro C'` induced by an equivalence `e : C ≌ C'`, where the morphisms of
`C'` lie in the universe `max v w`. It sends the pro-object presented by a cofiltered diagram
`F : I ⥤ C` to the pro-object presented by `AsSmall.down ⋙ F ⋙ e.functor`
(`CategoryTheory.Equivalence.limCompMapProIso`). -/
def mapPro : Pro C ⥤ Pro C' := e.op.mapInd.op

/-- The functor `e.mapPro` is fully faithful. -/
def fullyFaithfulMapPro : e.mapPro.FullyFaithful := e.op.fullyFaithfulMapInd.op

instance : e.mapPro.Full := (fullyFaithfulMapPro e).full

instance : e.mapPro.Faithful := (fullyFaithfulMapPro e).faithful

/-- The functor `e.mapPro` preserves limits indexed by small cofiltered categories. -/
instance (I : Type v) [SmallCategory I] [IsCofiltered I] : PreservesLimitsOfShape I e.mapPro :=
  preservesLimitsOfShape_op _ _

/-- The functor `e.mapPro` sends the constant pro-object on `X` to the constant pro-object on
`e.functor.obj X`, naturally in `X`. -/
def constCompMapProIso : Pro.const ⋙ e.mapPro ≅ e.functor ⋙ Pro.const :=
  NatIso.ofComponents (fun X ↦ (e.op.yonedaCompMapIndIso.app (Opposite.op X)).op.symm) fun f ↦
    Quiver.Hom.unop_inj (e.op.yonedaCompMapIndIso.inv.naturality f.op).symm

variable {I : Type v} [SmallCategory I] [IsCofiltered I]

/-- The image under `e.mapPro` of the limit cone `Pro.mkCone F`, transported to the diagram
`AsSmall.down ⋙ F ⋙ e.functor` by `constCompMapProIso` and reindexing along `AsSmall.equiv`, is a
limit cone. -/
private def mapProMkConeIsLimit (F : I ⥤ C) :
    IsLimit (((Cone.postcompose (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft F e.constCompMapProIso ≪≫ (Functor.associator _ _ _).symm).hom).obj
          (e.mapPro.mapCone (Pro.mkCone F))).whisker
      (AsSmall.equiv : I ≌ AsSmall.{max v w} I).symm.functor) :=
  ((IsLimit.postcomposeHomEquiv _ _).symm
    (isLimitOfPreserves e.mapPro (Pro.mkConeIsLimit F))).whiskerEquivalence _

/-- The comparison of `e.mapPro.obj (Pro.mk F)` with the pro-object presented by
`AsSmall.down ⋙ F ⋙ e.functor`. -/
private def mapProMkIso (F : I ⥤ C) :
    e.mapPro.obj (Pro.mk F) ≅ Pro.mk (AsSmall.down ⋙ F ⋙ e.functor : AsSmall.{max v w} I ⥤ C') :=
  (mapProMkConeIsLimit e F).conePointUniqueUpToIso
    (Pro.mkConeIsLimit (AsSmall.down ⋙ F ⋙ e.functor))

@[reassoc]
private theorem mapProMkIso_hom_π (F : I ⥤ C) (i : AsSmall.{max v w} I) :
    (mapProMkIso e F).hom ≫ Pro.π (AsSmall.down ⋙ F ⋙ e.functor) i =
      e.mapPro.map (Pro.π F (AsSmall.down.obj i)) ≫
        (constCompMapProIso e).hom.app (F.obj (AsSmall.down.obj i)) := by
  refine (IsLimit.conePointUniqueUpToIso_hom_comp _ _ i).trans ?_
  simp only [Cone.whisker_π, Cone.postcompose_obj_π, Functor.whiskerLeft_app, NatTrans.comp_app,
    Functor.mapCone_π_app, Pro.mkCone_π_app, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Iso.symm_hom, Functor.associator_hom_app, Functor.associator_inv_app, Category.comp_id,
    Category.id_comp]
  -- The sides now differ only in implicit arguments that `simp` cannot rewrite: the object
  -- `AsSmall.equiv.inverse.obj i` versus `AsSmall.down.obj i`, the cone point `(Pro.mkCone F).pt`
  -- versus `Pro.mk F`, and the instance path to `CategoryStruct (Pro C')`. They agree by unfolding.
  rfl

/-- The functor `e.mapPro` is computed levelwise: it sends the pro-object presented by a small
cofiltered diagram `F : I ⥤ C` to the pro-object presented by `AsSmall.down ⋙ F ⋙ e.functor`,
naturally in `F`. -/
def limCompMapProIso :
    (Pro.lim : (I ⥤ C) ⥤ Pro C) ⋙ e.mapPro ≅
      (Functor.whiskeringRight I C C').obj e.functor ⋙
        (Functor.whiskeringLeft (AsSmall.{max v w} I) I C').obj AsSmall.down ⋙ Pro.lim :=
  NatIso.ofComponents (mapProMkIso e) fun {F G} α ↦ by
    refine Pro.hom_ext fun i ↦ ?_
    have hc := e.constCompMapProIso.hom.naturality (α.app (AsSmall.down.obj i))
    dsimp only [Functor.comp_obj, Functor.comp_map] at hc
    simp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
      Functor.whiskeringRight_obj_obj, Functor.whiskeringLeft_obj_map,
      Functor.whiskeringRight_obj_map, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.assoc, mapProMkIso_hom_π, mapProMkIso_hom_π_assoc, ← hc,
      ← Functor.map_comp_assoc, Pro.lim_map_π]

/-- The levelwise comparison `limCompMapProIso` is compatible with the stage projections: the
image under `e.mapPro` of the projection of `Pro.mk F` to its stage `i` is, after composing with
`constCompMapProIso`, the projection of `Pro.mk (AsSmall.down ⋙ F ⋙ e.functor)` to the stage of
`AsSmall I` over `i`. -/
@[reassoc (attr := simp)]
theorem limCompMapProIso_hom_app_π (F : I ⥤ C) (i : AsSmall.{max v w} I) :
    (e.limCompMapProIso.hom.app F :
        e.mapPro.obj (Pro.mk F) ⟶ Pro.mk (AsSmall.down ⋙ F ⋙ e.functor)) ≫
        Pro.π (AsSmall.down ⋙ F ⋙ e.functor) i =
      e.mapPro.map (Pro.π F (AsSmall.down.obj i)) ≫
        e.constCompMapProIso.hom.app (F.obj (AsSmall.down.obj i)) :=
  mapProMkIso_hom_π e F i

/-- The inverse of `limCompMapProIso`, followed by the image of a stage projection, is the stage
projection of `Pro.mk (AsSmall.down ⋙ F ⋙ e.functor)`. -/
@[reassoc (attr := simp)]
theorem limCompMapProIso_inv_app_mapPro_map_π (F : I ⥤ C) (i : I) :
    (e.limCompMapProIso.inv.app F :
        Pro.mk (AsSmall.down ⋙ F ⋙ e.functor) ⟶ e.mapPro.obj (Pro.mk F)) ≫
        e.mapPro.map (Pro.π F i) ≫ e.constCompMapProIso.hom.app (F.obj i) =
      Pro.π (AsSmall.down ⋙ F ⋙ e.functor) (AsSmall.up.obj i) :=
  (Iso.inv_comp_eq (e.limCompMapProIso.app F)).mpr
    (limCompMapProIso_hom_app_π e F (AsSmall.up.obj i)).symm

/-- **The functor `e.mapPro` acts on stage representatives by `e.functor`.** If
`g : Y.obj i ⟶ Z.obj j` represents the morphism `f : Pro.mk Y ⟶ Pro.mk Z` at the stage `j` of `Z`,
then `e.functor.map g` represents `e.mapPro.map f`, read through `limCompMapProIso`, at the stage
of `AsSmall J` over `j`. -/
@[reassoc]
theorem mapPro_map_limCompMapProIso_hom_app_π {J : Type v} [SmallCategory J] [IsCofiltered J]
    {Y : I ⥤ C} {Z : J ⥤ C} {f : Pro.mk Y ⟶ Pro.mk Z} {i : I} {j : J} {g : Y.obj i ⟶ Z.obj j}
    (h : f ≫ Pro.π Z j = Pro.π Y i ≫ Pro.const.map g) :
    e.mapPro.map f ≫
        (e.limCompMapProIso.hom.app Z :
          e.mapPro.obj (Pro.mk Z) ⟶ Pro.mk (AsSmall.down ⋙ Z ⋙ e.functor)) ≫
          Pro.π (AsSmall.down ⋙ Z ⋙ e.functor) (AsSmall.up.obj j) =
      (e.limCompMapProIso.hom.app Y :
          e.mapPro.obj (Pro.mk Y) ⟶ Pro.mk (AsSmall.down ⋙ Y ⋙ e.functor)) ≫
        Pro.π (AsSmall.down ⋙ Y ⋙ e.functor) (AsSmall.up.obj i) ≫
          Pro.const.map (e.functor.map g) := by
  -- Restate `h` and the naturality of `constCompMapProIso` at the stages
  -- `AsSmall.down.obj (AsSmall.up.obj _)`, which are definitionally the stages `i` and `j`.
  have h' : f ≫ Pro.π Z (AsSmall.down.obj (AsSmall.up.obj j : AsSmall.{max v w} J)) =
      Pro.π Y (AsSmall.down.obj (AsSmall.up.obj i : AsSmall.{max v w} I)) ≫ Pro.const.map g := h
  have hn : e.mapPro.map (Pro.const.map g) ≫ e.constCompMapProIso.hom.app
        (Z.obj (AsSmall.down.obj (AsSmall.up.obj j : AsSmall.{max v w} J))) =
      e.constCompMapProIso.hom.app
          (Y.obj (AsSmall.down.obj (AsSmall.up.obj i : AsSmall.{max v w} I))) ≫
        Pro.const.map (e.functor.map g) :=
    e.constCompMapProIso.hom.naturality g
  rw [limCompMapProIso_hom_app_π, limCompMapProIso_hom_app_π_assoc, ← Functor.map_comp_assoc, h']
  exact (Functor.map_comp_assoc _ _ _ _).trans (congrArg (_ ≫ ·) hn)

end CategoryTheory.Equivalence

namespace TauCeti.Pro

variable (C : Type u) [Category.{v} C]

/-- The functor `Pro (ULiftHom.{w} C) ⥤ Pro (ULiftHom.{max w w'} C)` enlarging the universe of the
index categories of pro-objects of `C` from `Type (max v w)` to `Type (max v w w')`. It is the
functor `CategoryTheory.Equivalence.mapPro` of the identity-on-objects equivalence
`ULiftHom.{w} C ≌ ULiftHom.{max w w'} C`. -/
abbrev uliftIndex : Pro (ULiftHom.{w} C) ⥤ Pro (ULiftHom.{max w w'} C) :=
  (ULiftHom.equiv.symm.trans ULiftHom.equiv : ULiftHom.{w} C ≌ ULiftHom.{max w w'} C).mapPro

/-- The functor `Pro.uliftIndex` is fully faithful. -/
protected def uliftIndex.fullyFaithful : (uliftIndex.{w, w'} C).FullyFaithful :=
  Equivalence.fullyFaithfulMapPro _

/-- The functor `Pro.uliftIndex` sends the constant pro-object on `X` to the constant pro-object on
the same object of `C`, naturally in `X`. -/
def constCompUliftIndexIso :
    Pro.const ⋙ uliftIndex.{w, w'} C ≅ (ULiftHom.down ⋙ ULiftHom.up) ⋙ Pro.const :=
  Equivalence.constCompMapProIso _

variable {C} {I : Type (max v w)} [SmallCategory I] [IsCofiltered I]

/-- The functor `Pro.uliftIndex` sends the pro-object presented by a small cofiltered diagram
`F : I ⥤ ULiftHom.{w} C` to the pro-object presented by the same diagram, reindexed along
`AsSmall.down` and with morphisms lifted to `ULiftHom.{max w w'} C`, naturally in `F`. -/
def limCompUliftIndexIso :
    (Pro.lim : (I ⥤ ULiftHom.{w} C) ⥤ _) ⋙ uliftIndex.{w, w'} C ≅
      (Functor.whiskeringRight I _ _).obj (ULiftHom.down ⋙ ULiftHom.up) ⋙
        (Functor.whiskeringLeft (AsSmall.{max v w w'} I) I _).obj AsSmall.down ⋙ Pro.lim :=
  Equivalence.limCompMapProIso _

/-- The comparison `limCompUliftIndexIso` is compatible with the stage projections: the image
under `Pro.uliftIndex` of the projection of `Pro.mk F` to its stage `i` is, after composing with
`constCompUliftIndexIso`, the projection of the reindexed pro-object to the stage of `AsSmall I`
over `i`. -/
@[reassoc (attr := simp)]
theorem limCompUliftIndexIso_hom_app_π (F : I ⥤ ULiftHom.{w} C) (i : AsSmall.{max v w w'} I) :
    (limCompUliftIndexIso.hom.app F :
        (uliftIndex.{w, w'} C).obj (Pro.mk F) ⟶
          Pro.mk (AsSmall.down ⋙ F ⋙
            (ULiftHom.down ⋙ ULiftHom.up : ULiftHom.{w} C ⥤ ULiftHom.{max w w'} C))) ≫
        Pro.π (AsSmall.down ⋙ F ⋙
          (ULiftHom.down ⋙ ULiftHom.up : ULiftHom.{w} C ⥤ ULiftHom.{max w w'} C)) i =
      (uliftIndex.{w, w'} C).map (Pro.π F (AsSmall.down.obj i)) ≫
        (constCompUliftIndexIso C).hom.app (F.obj (AsSmall.down.obj i)) :=
  Equivalence.limCompMapProIso_hom_app_π _ F i

end TauCeti.Pro
