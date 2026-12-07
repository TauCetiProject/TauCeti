/-
Copyright (c) 2026 Tau Ceti Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import TauCeti.CategoryTheory.Profunctor.Framed

/-!
# Companion and conjoint framed identities

With loose arrows oriented as `Profunctor C D`, `F.toProfunctor` is the companion of `F` and
`F.toProfunctorRev` is its conjoint. Their unit cells are `F.profunctorUnitMap` with the
appropriate frames, and their counit cells are identity transformations. The laws below state
these frames explicitly.

The composition comparison is obtained by restricting Mathlib's left unitor at both endpoints.
-/

public section

universe v u u₁ u₂

namespace CategoryTheory.Functor

open Limits Types Profunctor Opposite

/-- Vertical companion identity for `F.toProfunctor`. -/
lemma framedVComp_profunctorUnitMap_id_toProfunctor {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) :
    framedVComp (F₁ := 𝟭 C) (G₁ := F) (F₂ := F) (G₂ := 𝟭 D)
      F.profunctorUnitMap (𝟙 F.toProfunctor) (Functor.id_comp F) (Functor.comp_id F) =
      F.profunctorUnitMap := by
  ext X Y f
  exact framedVComp_app_app_apply (F₁ := 𝟭 C) (G₁ := F) (F₂ := F) (G₂ := 𝟭 D)
    F.profunctorUnitMap (𝟙 F.toProfunctor) (Functor.id_comp F) (Functor.comp_id F) X Y f

/-- Vertical conjoint identity for `F.toProfunctorRev`. -/
lemma framedVComp_profunctorUnitMap_id_toProfunctorRev {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) :
    framedVComp (F₁ := F) (G₁ := 𝟭 C) (F₂ := 𝟭 D) (G₂ := F)
      F.profunctorUnitMap (𝟙 F.toProfunctorRev)
        (Functor.comp_id F) (Functor.id_comp F) =
      F.profunctorUnitMap := by
  ext X Y f
  exact framedVComp_app_app_apply (F₁ := F) (G₁ := 𝟭 C) (F₂ := 𝟭 D) (G₂ := F)
    F.profunctorUnitMap (𝟙 F.toProfunctorRev) (Functor.comp_id F) (Functor.id_comp F) X Y f

/-- Horizontal companion identity for `F.toProfunctor`. -/
lemma framedHComp_profunctorUnitMap_id_toProfunctor_comp {C D : Type u}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    framedHComp (F := 𝟭 C) (G := F) (H := 𝟭 D)
      F.profunctorUnitMap (𝟙 F.toProfunctor) ≫
        whiskerLeft₂Map F.toProfunctor.rightUnitor.hom (𝟭 C) (𝟭 D) =
      F.toProfunctor.leftUnitor.hom ≫ framedId F.toProfunctor := by
  refine comp_hom_ext fun X Y a f g ↦ ?_
  -- Coend generators and composite profunctor objects agree at default transparency;
  -- `erw` crosses that boundary without unfolding the coend construction.
  erw [NatTrans.comp_app_app_apply F.toProfunctor.leftUnitor.hom (framedId F.toProfunctor),
    framedId_app_app_apply, leftUnitor_hom_app_app_ι,
    NatTrans.comp_app_app_apply, whiskerLeft₂Map_app_app,
    framedHComp_app_app_ι, profunctorUnitMap_app_app_apply,
    rightUnitor_hom_app_app_ι]

/-- Horizontal conjoint identity for `F.toProfunctorRev`. -/
lemma framedHComp_id_toProfunctorRev_profunctorUnitMap_comp {C D : Type u}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    framedHComp (F := 𝟭 D) (G := F) (H := 𝟭 C)
      (𝟙 F.toProfunctorRev) F.profunctorUnitMap ≫
        whiskerLeft₂Map F.toProfunctorRev.leftUnitor.hom (𝟭 D) (𝟭 C) =
      F.toProfunctorRev.rightUnitor.hom ≫ framedId F.toProfunctorRev := by
  refine comp_hom_ext fun X Y a f g ↦ ?_
  -- Coend generators and composite profunctor objects agree at default transparency;
  -- `erw` crosses that boundary without unfolding the coend construction.
  erw [NatTrans.comp_app_app_apply F.toProfunctorRev.rightUnitor.hom (framedId F.toProfunctorRev),
    framedId_app_app_apply, rightUnitor_hom_app_app_ι,
    NatTrans.comp_app_app_apply, whiskerLeft₂Map_app_app,
    framedHComp_app_app_ι, profunctorUnitMap_app_app_apply,
    leftUnitor_hom_app_app_ι]

/-- Composing a companion with a conjoint over their common target recovers the identity
profunctor restricted along the two functors. On a coend generator `(g, h)`, the
isomorphism sends its class to `h ≫ g`. -/
def toProfunctorCompToProfunctorRevIso {C E : Type*} [Category* C] [Category* E]
    {D : Type u} [Category.{u} D] (F : C ⥤ D) (G : E ⥤ D) :
    F.toProfunctor.comp G.toProfunctorRev ≅ (Profunctor.id (C := D)).whiskerLeft₂ F G :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents
    (fun Y ↦ ((Profunctor.id (C := D)).leftUnitor.app (F.obj X)).app (op (G.obj Y.unop)))
    (fun {Y Y'} k ↦ by
      apply chosenCoend.hom_ext
      intro d
      ext ⟨g, h⟩
      -- The unitor components are evaluated after identifying the restricted coend types.
      have lhs := (congrArg
        (((Profunctor.id (C := D)).leftUnitor.hom.app (F.obj X)).app (op (G.obj Y'.unop)))
        (comp_obj_map_ι F.toProfunctor G.toProfunctorRev X k d g h)).trans
        (leftUnitor_hom_app_app_ι (Profunctor.id (C := D)) (F.obj X)
          (op (G.obj Y'.unop)) d g (G.map k.unop ≫ h))
      have rhs := congrArg (fun t ↦ G.map k.unop ≫ t)
        (leftUnitor_hom_app_app_ι (Profunctor.id (C := D)) (F.obj X)
          (op (G.obj Y.unop)) d g h)
      exact lhs.trans ((Category.assoc (G.map k.unop) h g).trans rhs.symm)))
    (fun {X X'} f ↦ by
      apply NatTrans.ext
      funext Y
      apply chosenCoend.hom_ext
      intro d
      ext ⟨g, h⟩
      -- The unitor components are evaluated after identifying the restricted coend types.
      have lhs := (congrArg
        (((Profunctor.id (C := D)).leftUnitor.hom.app (F.obj X')).app (op (G.obj Y.unop)))
        (comp_map_app_ι F.toProfunctor G.toProfunctorRev f Y d g h)).trans
        (leftUnitor_hom_app_app_ι (Profunctor.id (C := D)) (F.obj X')
          (op (G.obj Y.unop)) d (g ≫ F.map f) h)
      have rhs := congrArg (fun t ↦ t ≫ F.map f)
        (leftUnitor_hom_app_app_ι (Profunctor.id (C := D)) (F.obj X)
          (op (G.obj Y.unop)) d g h)
      exact lhs.trans ((Category.assoc h g (F.map f)).symm.trans rhs.symm))

@[simp]
lemma toProfunctorCompToProfunctorRevIso_hom_app_app_ι
    {C E : Type*} [Category* C] [Category* E] {D : Type u} [Category.{u} D]
    (F : C ⥤ D) (G : E ⥤ D) (X : C) (Y : Eᵒᵖ)
    (d : D) (g : d ⟶ F.obj X) (h : G.obj Y.unop ⟶ d) :
    dsimp% (((F.toProfunctorCompToProfunctorRevIso G).hom.app X).app Y)
        (chosenCoend.ι (F.toProfunctor.compDiagram G.toProfunctorRev X Y.unop) d (g, h)) =
      h ≫ g := by
  exact leftUnitor_hom_app_app_ι (Profunctor.id (C := D))
    (F.obj X) (op (G.obj Y.unop)) d g h

@[simp]
lemma toProfunctorCompToProfunctorRevIso_inv_app_app_apply
    {C E : Type*} [Category* C] [Category* E] {D : Type u} [Category.{u} D]
    (F : C ⥤ D) (G : E ⥤ D) (X : C) (Y : Eᵒᵖ) (f : G.obj Y.unop ⟶ F.obj X) :
    (((F.toProfunctorCompToProfunctorRevIso G).inv.app X).app Y f) =
      chosenCoend.ι (F.toProfunctor.compDiagram G.toProfunctorRev X Y.unop)
        (F.obj X) (𝟙 (F.obj X), f) := by
  exact leftUnitor_inv_app_app_apply (Profunctor.id (C := D))
    (F.obj X) (op (G.obj Y.unop)) f

end CategoryTheory.Functor
