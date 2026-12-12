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

The isomorphisms `toProfunctorCompIso` and `compToProfunctorRevIso` identify composition
with a companion on the left or a conjoint on the right with restriction along the functor,
using Mathlib's left and right unitors respectively. Their combination
`toProfunctorCompCompToProfunctorRevIso` gives simultaneous restriction at both endpoints.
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

/-- Composing a companion on the left with a profunctor restricts the covariant variable. -/
def toProfunctorCompIso {A : Type*} [Category* A] {C D : Type u} [Category.{u} C]
    [Category* D] (F : A ⥤ C) (P : Profunctor.{u} C D) :
    F.toProfunctor.comp P ≅ P.whiskerLeft₂ F (𝟭 D) :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents
    (fun Y ↦ (P.leftUnitor.app (F.obj X)).app Y)
    (fun {Y Y'} k ↦ by
      apply chosenCoend.hom_ext
      intro c
      ext ⟨f, p⟩
      have lhs := (congrArg ((P.leftUnitor.hom.app (F.obj X)).app Y')
        (comp_obj_map_ι F.toProfunctor P X k c f p)).trans
        (leftUnitor_hom_app_app_ι P (F.obj X) Y' c f ((P.obj c).map k p))
      have rhs := congrArg ((P.obj (F.obj X)).map k)
        (leftUnitor_hom_app_app_ι P (F.obj X) Y c f p)
      exact lhs.trans ((types_congr_hom ((P.map f).naturality k) p).trans rhs.symm)))
    (fun {X X'} g ↦ by
      apply NatTrans.ext
      funext Y
      apply chosenCoend.hom_ext
      intro c
      ext ⟨f, p⟩
      have lhs := (congrArg ((P.leftUnitor.hom.app (F.obj X')).app Y)
        (comp_map_app_ι F.toProfunctor P g Y c f p)).trans
        (leftUnitor_hom_app_app_ι P (F.obj X') Y c (f ≫ F.map g) p)
      have rhs := congrArg ((P.map (F.map g)).app Y)
        (leftUnitor_hom_app_app_ι P (F.obj X) Y c f p)
      exact lhs.trans ((types_congr_hom (NatTrans.congr_app (P.map_comp f (F.map g)) Y) p).trans
        rhs.symm))

@[simp]
lemma toProfunctorCompIso_hom_app_app_ι {A : Type*} [Category* A] {C D : Type u} [Category.{u} C]
    [Category* D] (F : A ⥤ C) (P : Profunctor.{u} C D) (X : A) (Y : Dᵒᵖ)
    (c : C) (f : c ⟶ F.obj X) (p : (P.obj c).obj Y) :
    dsimp% (((F.toProfunctorCompIso P).hom.app X).app Y)
        (chosenCoend.ι (F.toProfunctor.compDiagram P X Y.unop) c (f, p)) =
      (P.map f).app Y p :=
  leftUnitor_hom_app_app_ι P (F.obj X) Y c f p

@[simp]
lemma toProfunctorCompIso_inv_app_app_apply {A : Type*} [Category* A] {C D : Type u}
    [Category.{u} C] [Category* D] (F : A ⥤ C) (P : Profunctor.{u} C D) (X : A) (Y : Dᵒᵖ)
    (p : ((P.whiskerLeft₂ F (𝟭 D)).obj X).obj Y) :
    (((F.toProfunctorCompIso P).inv.app X).app Y p) =
      chosenCoend.ι (F.toProfunctor.compDiagram P X Y.unop) (F.obj X) (𝟙 (F.obj X), p) :=
  leftUnitor_inv_app_app_apply P (F.obj X) Y p

@[reassoc (attr := simp)]
lemma toProfunctorCompIso_hom_naturality {A C D : Type u} [Category* A] [Category.{u} C]
    [Category* D] (F : A ⥤ C) {P Q : Profunctor.{u} C D} (α : P ⟶ Q) :
    F.toProfunctor.whiskerLeft α ≫ (F.toProfunctorCompIso Q).hom =
      (F.toProfunctorCompIso P).hom ≫ whiskerLeft₂Map α F (𝟭 D) := by
  refine comp_hom_ext fun X Y c f p ↦ ?_
  -- Restricted coend components agree with the original components at default transparency.
  erw [NatTrans.comp_app_app_apply, NatTrans.comp_app_app_apply,
    whiskerLeft_app_app_ι, toProfunctorCompIso_hom_app_app_ι,
    toProfunctorCompIso_hom_app_app_ι, whiskerLeft₂Map_app_app]
  exact (types_congr_hom (NatTrans.congr_app (α.naturality f) Y) p).symm

end CategoryTheory.Functor

namespace CategoryTheory.Profunctor

open Limits Types Opposite

/-- Composing a profunctor with a conjoint on the right restricts the contravariant variable. -/
def compToProfunctorRevIso {C D : Type u} [Category* C] [Category.{u} D] {B : Type*} [Category* B]
    (P : Profunctor.{u} C D) (G : B ⥤ D) :
    P.comp G.toProfunctorRev ≅ P.whiskerLeft₂ (𝟭 C) G :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents
    (fun Y ↦ (P.rightUnitor.app X).app (op (G.obj Y.unop)))
    (fun {Y Y'} k ↦ by
      apply chosenCoend.hom_ext
      intro d
      ext ⟨p, g⟩
      have lhs := (congrArg ((P.rightUnitor.hom.app X).app (op (G.obj Y'.unop)))
        (comp_obj_map_ι P G.toProfunctorRev X k d p g)).trans
        (rightUnitor_hom_app_app_ι P X (op (G.obj Y'.unop)) d p (G.map k.unop ≫ g))
      have rhs := congrArg ((P.obj X).map (G.map k.unop).op)
        (rightUnitor_hom_app_app_ι P X (op (G.obj Y.unop)) d p g)
      have hcomp : (P.obj X).map (Quiver.Hom.op (G.map k.unop ≫ (g : G.obj Y.unop ⟶ d))) p =
          (P.obj X).map (G.map k.unop).op ((P.obj X).map (Quiver.Hom.op g) p) := by
        -- The conjoint element type unfolds to the hom `G.obj Y.unop ⟶ d`.
        erw [op_comp]
        exact types_congr_hom ((P.obj X).map_comp (Quiver.Hom.op g) (G.map k.unop).op) p
      exact lhs.trans (hcomp.trans rhs.symm)))
    (fun {X X'} f ↦ by
      apply NatTrans.ext
      funext Y
      apply chosenCoend.hom_ext
      intro d
      ext ⟨p, g⟩
      have lhs := (congrArg ((P.rightUnitor.hom.app X').app (op (G.obj Y.unop)))
        (comp_map_app_ι P G.toProfunctorRev f Y d p g)).trans
        (rightUnitor_hom_app_app_ι P X' (op (G.obj Y.unop)) d ((P.map f).app (op d) p) g)
      have rhs := congrArg ((P.map f).app (op (G.obj Y.unop)))
        (rightUnitor_hom_app_app_ι P X (op (G.obj Y.unop)) d p g)
      have hnat := types_congr_hom ((P.map f).naturality (Quiver.Hom.op (g : G.obj Y.unop ⟶ d))) p
      refine lhs.trans ?_
      -- The restricted component at `Y` is the original component at `op (G.obj Y.unop)`.
      erw [← hnat]
      exact rhs.symm)

@[simp]
lemma compToProfunctorRevIso_hom_app_app_ι {C D : Type u} [Category* C] [Category.{u} D]
    {B : Type*} [Category* B] (P : Profunctor.{u} C D) (G : B ⥤ D) (X : C) (Y : Bᵒᵖ)
    (d : D) (p : (P.obj X).obj (op d)) (g : G.obj Y.unop ⟶ d) :
    dsimp% (((P.compToProfunctorRevIso G).hom.app X).app Y)
        (chosenCoend.ι (P.compDiagram G.toProfunctorRev X Y.unop) d (p, g)) =
      (P.obj X).map g.op p :=
  rightUnitor_hom_app_app_ι P X (op (G.obj Y.unop)) d p g

@[simp]
lemma compToProfunctorRevIso_inv_app_app_apply {C D : Type u} [Category* C] [Category.{u} D]
    {B : Type*} [Category* B] (P : Profunctor.{u} C D) (G : B ⥤ D) (X : C) (Y : Bᵒᵖ)
    (p : ((P.whiskerLeft₂ (𝟭 C) G).obj X).obj Y) :
    (((P.compToProfunctorRevIso G).inv.app X).app Y p) =
      chosenCoend.ι (P.compDiagram G.toProfunctorRev X Y.unop)
        (G.obj Y.unop) (p, 𝟙 (G.obj Y.unop)) :=
  rightUnitor_inv_app_app_apply P X (op (G.obj Y.unop)) p

@[reassoc (attr := simp)]
lemma compToProfunctorRevIso_hom_naturality {C D B : Type u} [Category* C] [Category.{u} D]
    [Category* B] {P Q : Profunctor.{u} C D} (G : B ⥤ D) (α : P ⟶ Q) :
    Profunctor.whiskerRight G.toProfunctorRev α ≫ (Q.compToProfunctorRevIso G).hom =
      (P.compToProfunctorRevIso G).hom ≫ whiskerLeft₂Map α (𝟭 C) G := by
  refine comp_hom_ext fun X Y d p g ↦ ?_
  -- Restricted coend components agree with the original components at default transparency.
  erw [NatTrans.comp_app_app_apply, NatTrans.comp_app_app_apply,
    whiskerRight_app_app_ι, compToProfunctorRevIso_hom_app_app_ι,
    compToProfunctorRevIso_hom_app_app_ι, whiskerLeft₂Map_app_app]
  exact (types_congr_hom ((α.app X).naturality g.op) p).symm

end CategoryTheory.Profunctor

namespace CategoryTheory.Functor

open Limits Types Profunctor Opposite

/-- Composing a profunctor with a companion on the left and a conjoint on the right restricts it
along both functors. -/
def toProfunctorCompCompToProfunctorRevIso {A B C D : Type u} [Category* A] [Category* B]
    [Category.{u} C] [Category.{u} D] (F : A ⥤ C) (P : Profunctor.{u} C D) (G : B ⥤ D) :
    (F.toProfunctor.comp P).comp G.toProfunctorRev ≅ P.whiskerLeft₂ F G :=
  { hom := Profunctor.whiskerRight G.toProfunctorRev (F.toProfunctorCompIso P).hom
    inv := Profunctor.whiskerRight G.toProfunctorRev (F.toProfunctorCompIso P).inv
    hom_inv_id := by
      rw [← Profunctor.comp_whiskerRight, Iso.hom_inv_id, Profunctor.id_whiskerRight]
    inv_hom_id := by
      rw [← Profunctor.comp_whiskerRight, Iso.inv_hom_id, Profunctor.id_whiskerRight] } ≪≫
    (P.whiskerLeft₂ F (𝟭 D)).compToProfunctorRevIso G ≪≫
    P.whiskerLeft₂CompIso (𝟭 A) G F (𝟭 D)

@[simp]
lemma toProfunctorCompCompToProfunctorRevIso_hom_app_app_ι {A B C D : Type u}
    [Category* A] [Category* B] [Category.{u} C] [Category.{u} D]
    (F : A ⥤ C) (P : Profunctor.{u} C D) (G : B ⥤ D) (X : A) (Y : Bᵒᵖ)
    (c : C) (d : D) (f : c ⟶ F.obj X) (p : (P.obj c).obj (op d)) (g : G.obj Y.unop ⟶ d) :
    dsimp% (((F.toProfunctorCompCompToProfunctorRevIso P G).hom.app X).app Y)
        (chosenCoend.ι ((F.toProfunctor.comp P).compDiagram G.toProfunctorRev X Y.unop) d
          (chosenCoend.ι (F.toProfunctor.compDiagram P X d) c (f, p), g)) =
      (P.obj (F.obj X)).map g.op ((P.map f).app (op d) p) := by
  dsimp only [toProfunctorCompCompToProfunctorRevIso, Iso.trans_hom]
  -- Restricted coend components agree with the original components at default transparency.
  erw [NatTrans.comp_app_app_apply, NatTrans.comp_app_app_apply,
    whiskerRight_app_app_ι, toProfunctorCompIso_hom_app_app_ι,
    compToProfunctorRevIso_hom_app_app_ι, whiskerLeft₂CompIso_hom_app_app_apply]

@[simp]
lemma toProfunctorCompCompToProfunctorRevIso_inv_app_app_apply {A B C D : Type u}
    [Category* A] [Category* B] [Category.{u} C] [Category.{u} D]
    (F : A ⥤ C) (P : Profunctor.{u} C D) (G : B ⥤ D) (X : A) (Y : Bᵒᵖ)
    (p : ((P.whiskerLeft₂ F G).obj X).obj Y) :
    (((F.toProfunctorCompCompToProfunctorRevIso P G).inv.app X).app Y p) =
      chosenCoend.ι ((F.toProfunctor.comp P).compDiagram G.toProfunctorRev X Y.unop)
        (G.obj Y.unop)
        (chosenCoend.ι (F.toProfunctor.compDiagram P X (G.obj Y.unop))
          (F.obj X) (𝟙 (F.obj X), p), 𝟙 (G.obj Y.unop)) := by
  dsimp only [toProfunctorCompCompToProfunctorRevIso, Iso.trans_inv]
  -- Evaluate the identity comparison before inserting the two nested coend generators.
  erw [NatTrans.comp_app_app_apply, NatTrans.comp_app_app_apply,
    whiskerLeft₂CompIso_inv_app_app_apply, compToProfunctorRevIso_inv_app_app_apply,
    whiskerRight_app_app_ι, toProfunctorCompIso_inv_app_app_apply]

@[reassoc]
lemma toProfunctorCompCompToProfunctorRevIso_hom_naturality {A B C D : Type u}
    [Category* A] [Category* B] [Category.{u} C] [Category.{u} D]
    (F : A ⥤ C) {P Q : Profunctor.{u} C D} (G : B ⥤ D) (α : P ⟶ Q) :
    Profunctor.whiskerRight G.toProfunctorRev (F.toProfunctor.whiskerLeft α) ≫
        (F.toProfunctorCompCompToProfunctorRevIso Q G).hom =
      (F.toProfunctorCompCompToProfunctorRevIso P G).hom ≫ whiskerLeft₂Map α F G := by
  dsimp only [toProfunctorCompCompToProfunctorRevIso, Iso.trans_hom]
  calc
    _ = (Profunctor.whiskerRight G.toProfunctorRev (F.toProfunctor.whiskerLeft α) ≫
          Profunctor.whiskerRight G.toProfunctorRev (F.toProfunctorCompIso Q).hom) ≫
          ((Q.whiskerLeft₂ F (𝟭 D)).compToProfunctorRevIso G).hom ≫
          (Q.whiskerLeft₂CompIso (𝟭 A) G F (𝟭 D)).hom := by
      simp only [Category.assoc]
    _ = Profunctor.whiskerRight G.toProfunctorRev (F.toProfunctorCompIso P).hom ≫
          (Profunctor.whiskerRight G.toProfunctorRev (whiskerLeft₂Map α F (𝟭 D)) ≫
          ((Q.whiskerLeft₂ F (𝟭 D)).compToProfunctorRevIso G).hom) ≫
          (Q.whiskerLeft₂CompIso (𝟭 A) G F (𝟭 D)).hom := by
      rw [← Profunctor.comp_whiskerRight, toProfunctorCompIso_hom_naturality,
        Profunctor.comp_whiskerRight]
      simp only [Category.assoc]
    _ = Profunctor.whiskerRight G.toProfunctorRev (F.toProfunctorCompIso P).hom ≫
          ((P.whiskerLeft₂ F (𝟭 D)).compToProfunctorRevIso G).hom ≫
          (whiskerLeft₂Map (whiskerLeft₂Map α F (𝟭 D)) (𝟭 A) G ≫
          (Q.whiskerLeft₂CompIso (𝟭 A) G F (𝟭 D)).hom) := by
      rw [compToProfunctorRevIso_hom_naturality]
      simp only [Category.assoc]
    _ = _ := by
      rw [whiskerLeft₂CompIso_hom_naturality]
      simp only [Category.assoc]
      -- Composing either restriction functor with its identity functor leaves its action unchanged.
      rfl

end CategoryTheory.Functor
