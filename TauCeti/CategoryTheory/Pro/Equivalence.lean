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
fully faithful embedding of pro-objects of `C` indexed in `Type (max v w)` among those indexed in
`Type (max v w w')`. For instance, pro-simplicial sets of universe `u` indexed by categories in
`Type (u + 1)` embed fully faithfully among those indexed in any larger universe.

## Main definitions

* `CategoryTheory.Equivalence.mapPro e`: the functor `Pro C ⥤ Pro C'` induced by `e : C ≌ C'`.
* `CategoryTheory.Equivalence.fullyFaithfulMapPro e`: `e.mapPro` is fully faithful.
* `CategoryTheory.Equivalence.constCompMapProIso e`: `Pro.const ⋙ e.mapPro ≅ e.functor ⋙ Pro.const`.
* `CategoryTheory.Equivalence.limCompMapProIso e`: the levelwise description of `e.mapPro`.

## References

* M. Artin and B. Mazur, *Étale homotopy*, Lecture Notes in Math. 100, Appendix, §1.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, §6.1, by duality.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti

universe w v u u'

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

/-- The images under `e.mapPro` of the stage projections of `Pro.mk F`, as stage maps of a cone
over the diagram `AsSmall.down ⋙ F ⋙ e.functor`. -/
private def mapProMkCone (F : I ⥤ C) :
    Cone ((AsSmall.down ⋙ F ⋙ e.functor : AsSmall.{max v w} I ⥤ C') ⋙ Pro.const) where
  pt := e.mapPro.obj (Pro.mk F)
  π :=
    { app i := e.mapPro.map (Pro.π F (AsSmall.down.obj i)) ≫
        (constCompMapProIso e).hom.app (F.obj (AsSmall.down.obj i))
      naturality i j f := by
        have h := (constCompMapProIso e).hom.naturality (F.map (AsSmall.down.map f))
        dsimp only [Functor.comp_obj, Functor.comp_map] at h
        dsimp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
          Functor.comp_map]
        rw [Category.id_comp, Category.assoc, ← h, ← Functor.map_comp_assoc, Pro.π_naturality] }

private theorem mapProMkCone_π_app (F : I ⥤ C) (i : AsSmall.{max v w} I) :
    (mapProMkCone e F).π.app i = e.mapPro.map (Pro.π F (AsSmall.down.obj i)) ≫
      (constCompMapProIso e).hom.app (F.obj (AsSmall.down.obj i)) := (rfl)

/-- A cone over `AsSmall.down ⋙ F ⋙ e.functor`, read as a cone over the image under `e.mapPro`
of the presentation diagram of `Pro.mk F`. -/
private def mapProMkLiftCone (F : I ⥤ C)
    (s : Cone ((AsSmall.down ⋙ F ⋙ e.functor : AsSmall.{max v w} I ⥤ C') ⋙ Pro.const)) :
    Cone ((F ⋙ Pro.const) ⋙ e.mapPro) where
  pt := s.pt
  π :=
    { app i := s.π.app (AsSmall.up.obj i) ≫ (constCompMapProIso e).inv.app (F.obj i)
      naturality i j f := by
        have hw : s.π.app (AsSmall.up.obj i) ≫ Pro.const.map (e.functor.map (F.map f)) =
            s.π.app (AsSmall.up.obj j) := s.w (AsSmall.up.map f)
        have hc : Pro.const.map (e.functor.map (F.map f)) ≫
              (constCompMapProIso e).inv.app (F.obj j) =
            (constCompMapProIso e).inv.app (F.obj i) ≫ e.mapPro.map (Pro.const.map (F.map f)) :=
          (constCompMapProIso e).inv.naturality (F.map f)
        -- The legs of `s` have types only definitionally equal to those of the stage maps, so
        -- the steps are stated as terms rather than rewrites.
        calc _ = s.π.app (AsSmall.up.obj j) ≫ (constCompMapProIso e).inv.app (F.obj j) :=
              Category.id_comp _
          _ = (s.π.app (AsSmall.up.obj i) ≫ Pro.const.map (e.functor.map (F.map f))) ≫
                (constCompMapProIso e).inv.app (F.obj j) := congrArg (· ≫ _) hw.symm
          _ = s.π.app (AsSmall.up.obj i) ≫ (Pro.const.map (e.functor.map (F.map f)) ≫
                (constCompMapProIso e).inv.app (F.obj j)) := Category.assoc _ _ _
          _ = s.π.app (AsSmall.up.obj i) ≫ ((constCompMapProIso e).inv.app (F.obj i) ≫
                e.mapPro.map (Pro.const.map (F.map f))) := congrArg (_ ≫ ·) hc
          _ = _ := (Category.assoc _ _ _).symm }

private def mapProMkConeIsLimit (F : I ⥤ C) : IsLimit (mapProMkCone e F) :=
  let h := isLimitOfPreserves e.mapPro (Pro.mkConeIsLimit F)
  { lift s := h.lift (mapProMkLiftCone e F s)
    fac s i := (Category.assoc _ _ _).symm.trans
      ((Iso.eq_comp_inv ((constCompMapProIso e).app (F.obj (AsSmall.down.obj i)))).mp
        (h.fac (mapProMkLiftCone e F s) (AsSmall.down.obj i)))
    uniq s _ hm := h.hom_ext fun i ↦
      ((Iso.eq_comp_inv ((constCompMapProIso e).app (F.obj i))).mpr
        ((Category.assoc _ _ _).trans (hm (AsSmall.up.obj i)))).trans
          (h.fac (mapProMkLiftCone e F s) i).symm }

/-- The comparison of `e.mapPro.obj (Pro.mk F)` with the pro-object presented by
`AsSmall.down ⋙ F ⋙ e.functor`. -/
private def mapProMkIso (F : I ⥤ C) :
    e.mapPro.obj (Pro.mk F) ≅ Pro.mk (AsSmall.down ⋙ F ⋙ e.functor : AsSmall.{max v w} I ⥤ C') :=
  (mapProMkConeIsLimit e F).conePointUniqueUpToIso (Pro.mkConeIsLimit _)

@[reassoc]
private theorem mapProMkIso_hom_π (F : I ⥤ C) (i : AsSmall.{max v w} I) :
    (mapProMkIso e F).hom ≫ Pro.π (AsSmall.down ⋙ F ⋙ e.functor) i =
      e.mapPro.map (Pro.π F (AsSmall.down.obj i)) ≫
        (constCompMapProIso e).hom.app (F.obj (AsSmall.down.obj i)) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

/-- The functor `e.mapPro` is computed levelwise: it sends the pro-object presented by a small
cofiltered diagram `F : I ⥤ C` to the pro-object presented by `AsSmall.down ⋙ F ⋙ e.functor`,
naturally in `F`. -/
def limCompMapProIso :
    (Pro.lim : (I ⥤ C) ⥤ Pro C) ⋙ e.mapPro ≅
      (Functor.whiskeringRight I C C').obj e.functor ⋙
        (Functor.whiskeringLeft (AsSmall.{max v w} I) I C').obj AsSmall.down ⋙ Pro.lim :=
  NatIso.ofComponents (mapProMkIso e) fun {F G} α ↦ by
    refine Pro.hom_ext fun i ↦ ?_
    have hc := (constCompMapProIso e).hom.naturality (α.app (AsSmall.down.obj i))
    dsimp only [Functor.comp_obj, Functor.comp_map] at hc
    dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, Functor.whiskeringRight_obj_obj,
      Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskeringRight_obj_map]
    rw [Category.assoc, mapProMkIso_hom_π, ← Functor.map_comp_assoc, Pro.lim_map_π,
      Functor.map_comp_assoc, hc, Category.assoc, Pro.lim_map_π, mapProMkIso_hom_π_assoc]
    -- The two sides differ by unfolding the whiskered transformation at `i`.
    rfl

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
