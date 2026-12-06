/-
Copyright (c) 2026 Tau Ceti Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import TauCeti.CategoryTheory.Profunctor.Framed
public import Mathlib.CategoryTheory.Profunctor.Bicategory
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Companion and conjoint profunctors of a functor

This file develops the companion and conjoint framed cells attached to a functor `F : C ⥤ D`,
constructs the bicategorical adjunction `F.toProfunctor ⊣ F.toProfunctorRev` in `ProfCat.{u, u}`,
and characterizes full faithfulness of `F` in terms of invertibility of the unit of this
adjunction (and equivalently of `Profunctor.unitMap F`).

## Main results

* `CategoryTheory.Functor.toProfunctorIdIso` and `CategoryTheory.Functor.toProfunctorRevIdIso`:
  identifications of `(𝟭 C).toProfunctor` and `(𝟭 C).toProfunctorRev` with `Profunctor.id`.
* `CategoryTheory.Functor.toProfunctorUnit`, `CategoryTheory.Functor.toProfunctorCounit`,
  `CategoryTheory.Functor.toProfunctorRevUnit`, and `CategoryTheory.Functor.toProfunctorRevCounit`:
  the companion and conjoint unit and counit framed cells, together with their vertical and
  horizontal companion/conjoint identities.
* `CategoryTheory.Functor.toProfunctorCompToProfunctorRevIso`:
  the isomorphism `F.toProfunctor.comp F.toProfunctorRev ≅ (Profunctor.id).whiskerLeft₂ F F`.
* `CategoryTheory.Functor.toProfunctorAdjunction`:
  the adjunction `F.toProfunctor ⊣ F.toProfunctorRev` in the bicategory `ProfCat.{u, u}`, showing
  that `F.toProfunctor` is the companion and `F.toProfunctorRev` is the conjoint of `F`.
* `CategoryTheory.Profunctor.isIso_unitMap_iff` and
  `CategoryTheory.Functor.isIso_toProfunctorAdjunction_unit_iff`: `Profunctor.unitMap F` (and
  equivalently `F.toProfunctorAdjunction.unit`) is an isomorphism if and only if `F` is fully
  faithful.

## References

* Michael Shulman, *Framed bicategories and monoidal fibrations*,
  Theory and Applications of Categories 20 (2008), 650–738.
-/

public section

universe w v u v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits Types Profunctor Opposite Bicategory

section Helpers

private lemma leftUnitor_hom_app_app_ι {A : Type u} [Category.{u} A] {B : Type u} [Category* B]
    (P : Profunctor.{u} A B) (X : A) (Y : Bᵒᵖ) (a : A) (f : a ⟶ X) (p : (P.obj a).obj Y) :
    ((P.leftUnitor).hom.app X).app Y
        (chosenCoend.ι (Profunctor.id.compDiagram P X Y.unop) a (f, p)) =
      (P.map f).app Y p := by
  rw [chosenCoend.ι_apply]
  exact leftUnitor_hom_app_app_mk P X Y a f p

private lemma rightUnitor_hom_app_app_ι {A : Type u} [Category* A] {B : Type u} [Category.{u} B]
    (P : Profunctor.{u} A B) (X : A) (Y : Bᵒᵖ) (b : B) (p : (P.obj X).obj (op b))
    (g : Y.unop ⟶ b) :
    ((P.rightUnitor).hom.app X).app Y
        (chosenCoend.ι (P.compDiagram Profunctor.id X Y.unop) b (p, g)) =
      (P.obj X).map g.op p := by
  rw [chosenCoend.ι_apply]
  exact rightUnitor_hom_app_app_mk P X Y b p g

private lemma associator_hom_app_app_ι {A B C D : Type u}
    [Category* A] [Category* B] [Category* C] [Category* D]
    (P : Profunctor.{max w u} A B) (Q : Profunctor.{max w u} B C) (R : Profunctor.{max w u} C D)
    (X : A) (Y : Dᵒᵖ) (b : B) (c : C)
    (p : (P.obj X).obj (op b)) (q : (Q.obj b).obj (op c)) (r : (R.obj c).obj Y) :
    (((associator.{w} P Q R).hom.app X).app Y)
        (chosenCoend.ι ((P.comp Q).compDiagram R X Y.unop) c
          (chosenCoend.ι (P.compDiagram Q X c) b (p, q), r)) =
      chosenCoend.ι (P.compDiagram (Q.comp R) X Y.unop) b
        (p, chosenCoend.ι (Q.compDiagram R b Y.unop) c (q, r)) := by
  simp only [chosenCoend.ι_apply]
  exact associator_hom_app_app_mk P Q R X Y b c p q r

private lemma associator_inv_app_app_ι {A B C D : Type u}
    [Category* A] [Category* B] [Category* C] [Category* D]
    (P : Profunctor.{max w u} A B) (Q : Profunctor.{max w u} B C) (R : Profunctor.{max w u} C D)
    (X : A) (Y : Dᵒᵖ) (b : B) (c : C)
    (p : (P.obj X).obj (op b)) (q : (Q.obj b).obj (op c)) (r : (R.obj c).obj Y) :
    (((associator.{w} P Q R).inv.app X).app Y)
        (chosenCoend.ι (P.compDiagram (Q.comp R) X Y.unop) b
          (p, chosenCoend.ι (Q.compDiagram R b Y.unop) c (q, r))) =
      chosenCoend.ι ((P.comp Q).compDiagram R X Y.unop) c
        (chosenCoend.ι (P.compDiagram Q X c) b (p, q), r) := by
  simp only [chosenCoend.ι_apply]
  exact associator_inv_app_app_mk P Q R X Y b c p q r

private lemma whiskerLeft_app_app_ι {A B C : Type u}
    [Category* A] [Category* B] [Category* C]
    (P : Profunctor.{max u w} A B) {Q R : Profunctor.{max u w} B C} (f : Q ⟶ R)
    (X : A) (Y : Cᵒᵖ) (b : B) (p : (P.obj X).obj (op b)) (q : (Q.obj b).obj Y) :
    ((P.whiskerLeft f).app X).app Y (chosenCoend.ι (P.compDiagram Q X Y.unop) b (p, q)) =
      chosenCoend.ι (P.compDiagram R X Y.unop) b (p, (f.app b).app Y q) := by
  rcases Y with ⟨Y⟩
  rw [whiskerLeft_app_app, chosenCoend.ι_apply]
  exact (chosenCoend.ι_apply (F := P.compDiagram R X Y) b (p, (f.app b).app (op Y) q)).symm

private lemma whiskerRight_app_app_ι {A B C : Type u}
    [Category* A] [Category* B] [Category* C]
    {P Q : Profunctor.{max u w} A B} (R : Profunctor.{max u w} B C) (f : P ⟶ Q)
    (X : A) (Y : Cᵒᵖ) (b : B) (p : (P.obj X).obj (op b)) (r : (R.obj b).obj Y) :
    ((Profunctor.whiskerRight R f).app X).app Y
        (chosenCoend.ι (P.compDiagram R X Y.unop) b (p, r)) =
      chosenCoend.ι (Q.compDiagram R X Y.unop) b ((f.app X).app (op b) p, r) := by
  rcases Y with ⟨Y⟩
  rw [whiskerRight_app_app, chosenCoend.ι_apply]
  exact (chosenCoend.ι_apply (F := Q.compDiagram R X Y) b ((f.app X).app (op b) p, r)).symm

private lemma comp_hom_ext {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] (P : Profunctor.{max u w} A B) (P' : Profunctor.{max u w} B C)
    {Q : Profunctor.{max u w} A C} {α β : P.comp P' ⟶ Q}
    (h : ∀ (X : A) (Y : Cᵒᵖ) (b : B) (p : (P.obj X).obj (op b)) (p' : (P'.obj b).obj Y),
      ((α.app X).app Y) (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p')) =
      ((β.app X).app Y) (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p'))) :
    α = β := by
  refine NatTrans.ext (funext fun X ↦ NatTrans.ext (funext fun Y ↦ ?_))
  apply chosenCoend.hom_ext
  intro b
  ext ⟨p, p'⟩
  exact (types_comp_apply _ _ (p, p')).trans
    ((h X Y b p p').trans (types_comp_apply _ _ (p, p')).symm)

private lemma comp_obj_map_ι {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] (P : Profunctor.{max u w} A B) (P' : Profunctor.{max u w} B C)
    (X : A) {Y Y' : Cᵒᵖ} (g : Y ⟶ Y') (b : B)
    (p : (P.obj X).obj (op b)) (p' : (P'.obj b).obj Y) :
    ((P.comp P').obj X).map g (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p')) =
      chosenCoend.ι (P.compDiagram P' X Y'.unop) b (p, (P'.obj b).map g p') := by
  rcases Y with ⟨Y⟩
  rcases Y' with ⟨Y'⟩
  have hL : ((P.comp P').obj X).map g (chosenCoend.ι (P.compDiagram P' X Y) b (p, p')) =
      (chosenCoend.ι (P.compDiagram P' X Y) b ≫
        chosenCoend.map (P.compDiagramMap P' (𝟙 X) g.unop)) (p, p') := rfl
  have him := congrArg (fun φ ↦ φ (p, p')) (chosenCoend.ι_map (P.compDiagramMap P' (𝟙 X) g.unop) b)
  have hR : ((((P.compDiagramMap P' (𝟙 X) g.unop).app (op b)).app b ≫
        chosenCoend.ι (P.compDiagram P' X Y') b) (p, p')) =
      chosenCoend.ι (P.compDiagram P' X Y') b
        ((P.map (𝟙 X)).app (op b) p, (P'.obj b).map g p') := rfl
  have hid := types_congr_hom (NatTrans.congr_app (P.map_id X) (op b)) p
  exact hL.trans (him.trans (hR.trans (congrArg (fun u ↦
    chosenCoend.ι (P.compDiagram P' X Y') b (u, (P'.obj b).map g p')) hid)))

private lemma comp_map_app_ι {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] (P : Profunctor.{max u w} A B) (P' : Profunctor.{max u w} B C)
    {X X' : A} (f : X ⟶ X') (Y : Cᵒᵖ) (b : B)
    (p : (P.obj X).obj (op b)) (p' : (P'.obj b).obj Y) :
    ((P.comp P').map f).app Y (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p')) =
      chosenCoend.ι (P.compDiagram P' X' Y.unop) b ((P.map f).app (op b) p, p') := by
  rcases Y with ⟨Y⟩
  have hL : ((P.comp P').map f).app (op Y) (chosenCoend.ι (P.compDiagram P' X Y) b (p, p')) =
      (chosenCoend.ι (P.compDiagram P' X Y) b ≫
        chosenCoend.map (P.compDiagramMap P' f (𝟙 Y))) (p, p') := rfl
  have him := congrArg (fun φ ↦ φ (p, p')) (chosenCoend.ι_map (P.compDiagramMap P' f (𝟙 Y)) b)
  have hR : ((((P.compDiagramMap P' f (𝟙 Y)).app (op b)).app b ≫
        chosenCoend.ι (P.compDiagram P' X' Y) b) (p, p')) =
      chosenCoend.ι (P.compDiagram P' X' Y) b
        ((P.map f).app (op b) p, (P'.obj b).map (𝟙 (op Y)) p') := rfl
  have hid := types_congr_hom ((P'.obj b).map_id (op Y)) p'
  exact hL.trans (him.trans (hR.trans (congrArg (fun v ↦
    chosenCoend.ι (P.compDiagram P' X' Y) b ((P.map f).app (op b) p, v)) hid)))

end Helpers

namespace Functor

section Identities

/-- The companion profunctor of the identity functor `𝟭 C` is isomorphic to `Profunctor.id`. -/
def toProfunctorIdIso (C : Type u) [Category.{v} C] :
    (𝟭 C).toProfunctor ≅ Profunctor.id (C := C) :=
  Iso.refl _

@[simp]
lemma toProfunctorIdIso_hom_app_app_apply (C : Type u) [Category.{v} C]
    (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    ((toProfunctorIdIso C).hom.app X).app Y f = f := by
  dsimp only [toProfunctorIdIso]
  rfl

@[simp]
lemma toProfunctorIdIso_inv_app_app_apply (C : Type u) [Category.{v} C]
    (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    ((toProfunctorIdIso C).inv.app X).app Y f = f := by
  dsimp only [toProfunctorIdIso]
  rfl

/-- The conjoint profunctor of the identity functor `𝟭 C` is isomorphic to `Profunctor.id`. -/
def toProfunctorRevIdIso (C : Type u) [Category.{v} C] :
    (𝟭 C).toProfunctorRev ≅ Profunctor.id (C := C) :=
  Iso.refl _

@[simp]
lemma toProfunctorRevIdIso_hom_app_app_apply (C : Type u) [Category.{v} C]
    (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    ((toProfunctorRevIdIso C).hom.app X).app Y f = f := by
  dsimp only [toProfunctorRevIdIso]
  rfl

@[simp]
lemma toProfunctorRevIdIso_inv_app_app_apply (C : Type u) [Category.{v} C]
    (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    ((toProfunctorRevIdIso C).inv.app X).app Y f = f := by
  dsimp only [toProfunctorRevIdIso]
  rfl

end Identities

section CompanionConjointCells

/-- The unit framed cell witnessing `F.toProfunctor` as the companion of `F`. -/
def toProfunctorUnit {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) :
    Profunctor.id (C := C) ⟶ F.toProfunctor.whiskerLeft₂ (𝟭 C) F where
  app X :=
    { app Y := TypeCat.ofHom fun f ↦ F.map f
      naturality Y Y' g := by
        ext f
        have hL : (((Profunctor.id (C := C)).obj X).map g ≫
            TypeCat.ofHom fun h ↦ F.map h) f = F.map (g.unop ≫ f) := rfl
        have hR : ((TypeCat.ofHom fun h ↦ F.map h) ≫
            ((F.toProfunctor.whiskerLeft₂ (𝟭 C) F).obj X).map g) f =
            F.map g.unop ≫ F.map f := rfl
        exact hL.trans ((F.map_comp g.unop f).trans hR.symm) }
  naturality X X' f := by
    ext Y g
    have hL : ((((Profunctor.id (C := C)).map f).app Y) ≫
        TypeCat.ofHom fun h ↦ F.map h) g = F.map (g ≫ f) := rfl
    have hR : ((TypeCat.ofHom fun h ↦ F.map h) ≫
        ((F.toProfunctor.whiskerLeft₂ (𝟭 C) F).map f).app Y) g =
        F.map g ≫ F.map f := rfl
    exact hL.trans ((F.map_comp g f).trans hR.symm)

@[simp]
lemma toProfunctorUnit_app_app_apply {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    ((F.toProfunctorUnit.app X).app Y f) = F.map f := by
  dsimp only [toProfunctorUnit]
  rfl

/-- The counit framed cell witnessing `F.toProfunctor` as the companion of `F`. -/
def toProfunctorCounit {C : Type u₁} [Category* C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) :
    F.toProfunctor ⟶ (Profunctor.id (C := D)).whiskerLeft₂ F (𝟭 D) :=
  𝟙 F.toProfunctor

@[simp]
lemma toProfunctorCounit_app_app_apply {C : Type u₁} [Category* C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) (X : C) (Y : Dᵒᵖ) (f : Y.unop ⟶ F.obj X) :
    ((F.toProfunctorCounit.app X).app Y f) = f := by
  dsimp only [toProfunctorCounit]
  rfl

/-- The unit framed cell witnessing `F.toProfunctorRev` as the conjoint of `F`. -/
def toProfunctorRevUnit {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) :
    Profunctor.id (C := C) ⟶ F.toProfunctorRev.whiskerLeft₂ F (𝟭 C) where
  app X :=
    { app Y := TypeCat.ofHom fun f ↦ F.map f
      naturality Y Y' g := by
        ext f
        have hL : (((Profunctor.id (C := C)).obj X).map g ≫
            TypeCat.ofHom fun h ↦ F.map h) f = F.map (g.unop ≫ f) := rfl
        have hR : ((TypeCat.ofHom fun h ↦ F.map h) ≫
            ((F.toProfunctorRev.whiskerLeft₂ F (𝟭 C)).obj X).map g) f =
            F.map g.unop ≫ F.map f := rfl
        exact hL.trans ((F.map_comp g.unop f).trans hR.symm) }
  naturality X X' f := by
    ext Y g
    have hL : ((((Profunctor.id (C := C)).map f).app Y) ≫
        TypeCat.ofHom fun h ↦ F.map h) g = F.map (g ≫ f) := rfl
    have hR : ((TypeCat.ofHom fun h ↦ F.map h) ≫
        ((F.toProfunctorRev.whiskerLeft₂ F (𝟭 C)).map f).app Y) g =
        F.map g ≫ F.map f := rfl
    exact hL.trans ((F.map_comp g f).trans hR.symm)

@[simp]
lemma toProfunctorRevUnit_app_app_apply {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    ((F.toProfunctorRevUnit.app X).app Y f) = F.map f := by
  dsimp only [toProfunctorRevUnit]
  rfl

/-- The counit framed cell witnessing `F.toProfunctorRev` as the conjoint of `F`. -/
def toProfunctorRevCounit {C : Type u₁} [Category* C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) :
    F.toProfunctorRev ⟶ (Profunctor.id (C := D)).whiskerLeft₂ (𝟭 D) F :=
  𝟙 F.toProfunctorRev

@[simp]
lemma toProfunctorRevCounit_app_app_apply {C : Type u₁} [Category* C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) (X : D) (Y : Cᵒᵖ) (f : F.obj Y.unop ⟶ X) :
    ((F.toProfunctorRevCounit.app X).app Y f) = f := by
  dsimp only [toProfunctorRevCounit]
  rfl

/-- Vertical companion identity for `F.toProfunctor`. -/
lemma toProfunctorUnit_framedVComp_counit {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) :
    framedVComp F.toProfunctorUnit F.toProfunctorCounit (Functor.id_comp F) (Functor.comp_id F) =
      unitMap F := by
  ext X Y f
  exact (framedVComp_app_app_apply F.toProfunctorUnit F.toProfunctorCounit X Y f).trans
    ((toProfunctorCounit_app_app_apply F X (op (F.obj Y.unop)) _).trans
      ((toProfunctorUnit_app_app_apply F X Y f).trans (unitMap_app_app_apply F X Y f).symm))

/-- Vertical conjoint identity for `F.toProfunctorRev`. -/
lemma toProfunctorRevUnit_framedVComp_counit {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) :
    framedVComp F.toProfunctorRevUnit F.toProfunctorRevCounit
        (Functor.comp_id F) (Functor.id_comp F) =
      unitMap F := by
  ext X Y f
  exact (framedVComp_app_app_apply F.toProfunctorRevUnit F.toProfunctorRevCounit X Y f).trans
    ((toProfunctorRevCounit_app_app_apply F (F.obj X) Y _).trans
      ((toProfunctorRevUnit_app_app_apply F X Y f).trans (unitMap_app_app_apply F X Y f).symm))

/-- Horizontal companion identity for `F.toProfunctor`. -/
lemma toProfunctorUnit_framedHComp_counit {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) :
    framedHComp F.toProfunctorUnit F.toProfunctorCounit ≫
        whiskerLeft₂Map F.toProfunctor.rightUnitor.hom (𝟭 C) (𝟭 D) =
      F.toProfunctor.leftUnitor.hom ≫ framedId F.toProfunctor := by
  refine comp_hom_ext Profunctor.id F.toProfunctor fun X Y a f g ↦ ?_
  rcases Y with ⟨Y⟩
  have lhs₁ : ((framedHComp F.toProfunctorUnit F.toProfunctorCounit ≫
        whiskerLeft₂Map F.toProfunctor.rightUnitor.hom (𝟭 C) (𝟭 D)).app X).app (op Y)
      (chosenCoend.ι (Profunctor.id.compDiagram F.toProfunctor X Y) a (f, g)) =
      (F.toProfunctor.rightUnitor.hom.app X).app (op Y)
        (((framedHComp F.toProfunctorUnit F.toProfunctorCounit).app X).app (op Y)
          (chosenCoend.ι (Profunctor.id.compDiagram F.toProfunctor X Y) a (f, g))) := by
    simp only [NatTrans.comp_app, whiskerLeft₂Map_app_app, Functor.id_obj]
    rfl
  have lhs₂ := congrArg ((F.toProfunctor.rightUnitor.hom.app X).app (op Y))
    (framedHComp_app_app_ι F.toProfunctorUnit F.toProfunctorCounit X (op Y) a f g)
  have lhs₃ := rightUnitor_hom_app_app_ι F.toProfunctor X (op Y) (F.obj a) (F.map f) g
  have rhs₁ : ((F.toProfunctor.leftUnitor.hom ≫ framedId F.toProfunctor).app X).app (op Y)
      (chosenCoend.ι (Profunctor.id.compDiagram F.toProfunctor X Y) a (f, g)) =
      (F.toProfunctor.leftUnitor.hom.app X).app (op Y)
        (chosenCoend.ι (Profunctor.id.compDiagram F.toProfunctor X Y) a (f, g)) := by
    have h1 : ((F.toProfunctor.leftUnitor.hom ≫ framedId F.toProfunctor).app X).app (op Y)
        (chosenCoend.ι (Profunctor.id.compDiagram F.toProfunctor X Y) a (f, g)) =
        ((framedId F.toProfunctor).app X).app (op Y)
          ((F.toProfunctor.leftUnitor.hom.app X).app (op Y)
            (chosenCoend.ι (Profunctor.id.compDiagram F.toProfunctor X Y) a (f, g))) := rfl
    exact h1.trans (framedId_app_app_apply F.toProfunctor X (op Y) _)
  have rhs₂ := leftUnitor_hom_app_app_ι F.toProfunctor X (op Y) a f g
  exact lhs₁.trans (lhs₂.trans (lhs₃.trans (rhs₁.trans rhs₂).symm))

/-- Horizontal conjoint identity for `F.toProfunctorRev`. -/
lemma toProfunctorRevCounit_framedHComp_unit {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) :
    framedHComp F.toProfunctorRevCounit F.toProfunctorRevUnit ≫
        whiskerLeft₂Map F.toProfunctorRev.leftUnitor.hom (𝟭 D) (𝟭 C) =
      F.toProfunctorRev.rightUnitor.hom ≫ framedId F.toProfunctorRev := by
  refine comp_hom_ext F.toProfunctorRev Profunctor.id fun X Y a f g ↦ ?_
  rcases Y with ⟨Y⟩
  have lhs₁ : ((framedHComp F.toProfunctorRevCounit F.toProfunctorRevUnit ≫
        whiskerLeft₂Map F.toProfunctorRev.leftUnitor.hom (𝟭 D) (𝟭 C)).app X).app (op Y)
      (chosenCoend.ι (F.toProfunctorRev.compDiagram Profunctor.id X Y) a (f, g)) =
      (F.toProfunctorRev.leftUnitor.hom.app X).app (op Y)
        (((framedHComp F.toProfunctorRevCounit F.toProfunctorRevUnit).app X).app (op Y)
          (chosenCoend.ι (F.toProfunctorRev.compDiagram Profunctor.id X Y) a (f, g))) := by
    simp only [NatTrans.comp_app, whiskerLeft₂Map_app_app, Functor.id_obj]
    rfl
  have lhs₂ := congrArg ((F.toProfunctorRev.leftUnitor.hom.app X).app (op Y))
    (framedHComp_app_app_ι F.toProfunctorRevCounit F.toProfunctorRevUnit X (op Y) a f g)
  have lhs₃ := leftUnitor_hom_app_app_ι F.toProfunctorRev X (op Y) (F.obj a) f (F.map g)
  have rhs₁ : ((F.toProfunctorRev.rightUnitor.hom ≫ framedId F.toProfunctorRev).app X).app (op Y)
      (chosenCoend.ι (F.toProfunctorRev.compDiagram Profunctor.id X Y) a (f, g)) =
      (F.toProfunctorRev.rightUnitor.hom.app X).app (op Y)
        (chosenCoend.ι (F.toProfunctorRev.compDiagram Profunctor.id X Y) a (f, g)) := by
    have h1 : ((F.toProfunctorRev.rightUnitor.hom ≫ framedId F.toProfunctorRev).app X).app (op Y)
        (chosenCoend.ι (F.toProfunctorRev.compDiagram Profunctor.id X Y) a (f, g)) =
        ((framedId F.toProfunctorRev).app X).app (op Y)
          ((F.toProfunctorRev.rightUnitor.hom.app X).app (op Y)
            (chosenCoend.ι (F.toProfunctorRev.compDiagram Profunctor.id X Y) a (f, g))) := rfl
    exact h1.trans (framedId_app_app_apply F.toProfunctorRev X (op Y) _)
  have rhs₂ := rightUnitor_hom_app_app_ι F.toProfunctorRev X (op Y) a f g
  exact lhs₁.trans (lhs₂.trans (lhs₃.trans (rhs₁.trans rhs₂).symm))

end CompanionConjointCells

section CompIso

private def toProfunctorCompRevHomMap {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X Y : C) (d : D) :
    ((F.toProfunctor.compDiagram F.toProfunctorRev X Y).obj (op d)).obj d ⟶
      (F.obj Y ⟶ F.obj X) :=
  ↾fun p : (d ⟶ F.obj X) × (F.obj Y ⟶ d) ↦ p.2 ≫ p.1

private lemma toProfunctorCompRevHomMap_condition {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X Y : C) ⦃d₁ d₂ : D⦄ (k : d₁ ⟶ d₂) :
    ((F.toProfunctor.compDiagram F.toProfunctorRev X Y).map k.op).app d₁ ≫
        toProfunctorCompRevHomMap F X Y d₁ =
      ((F.toProfunctor.compDiagram F.toProfunctorRev X Y).obj (op d₂)).map k ≫
        toProfunctorCompRevHomMap F X Y d₂ := by
  ext ⟨g, h⟩
  have hL : ((((F.toProfunctor.compDiagram F.toProfunctorRev X Y).map k.op).app d₁ ≫
      toProfunctorCompRevHomMap F X Y d₁) (g, h)) = h ≫ (k ≫ g) := rfl
  have hR : ((((F.toProfunctor.compDiagram F.toProfunctorRev X Y).obj (op d₂)).map k ≫
      toProfunctorCompRevHomMap F X Y d₂) (g, h)) = (h ≫ k) ≫ g := rfl
  exact hL.trans ((Category.assoc h k g).symm.trans hR.symm)

private def toProfunctorCompRevHomApp {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X : C) (Y : Cᵒᵖ) :
    ((F.toProfunctor.comp F.toProfunctorRev).obj X).obj Y ⟶
      (((Profunctor.id (C := D)).whiskerLeft₂ F F).obj X).obj Y :=
  chosenCoend.desc (toProfunctorCompRevHomMap F X Y.unop)
    (toProfunctorCompRevHomMap_condition F X Y.unop)

private lemma toProfunctorCompRevHomApp_ι {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X : C) (Y : Cᵒᵖ) (d : D) (g : d ⟶ F.obj X) (h : F.obj Y.unop ⟶ d) :
    toProfunctorCompRevHomApp F X Y
        (chosenCoend.ι (F.toProfunctor.compDiagram F.toProfunctorRev X Y.unop) d (g, h)) =
      h ≫ g := by
  rcases Y with ⟨Y⟩
  exact congrArg (fun φ ↦ φ (g, h)) (chosenCoend.ι_desc (toProfunctorCompRevHomMap F X Y)
    (toProfunctorCompRevHomMap_condition F X Y) d)

private def toProfunctorCompRevComponentIso {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X : C) (Y : Cᵒᵖ) :
    ((F.toProfunctor.comp F.toProfunctorRev).obj X).obj Y ≅
      (((Profunctor.id (C := D)).whiskerLeft₂ F F).obj X).obj Y where
  hom := toProfunctorCompRevHomApp F X Y
  inv := ↾fun u ↦ chosenCoend.ι (F.toProfunctor.compDiagram F.toProfunctorRev X Y.unop)
    (F.obj X) (𝟙 (F.obj X), u)
  hom_inv_id := by
    apply chosenCoend.hom_ext
    intro d
    ext ⟨g, h⟩
    have h₁ := congrArg (fun u ↦ chosenCoend.ι (F.toProfunctor.compDiagram F.toProfunctorRev X
        Y.unop) (F.obj X) (𝟙 (F.obj X), u))
      (toProfunctorCompRevHomApp_ι F X Y d g h)
    have hcond := types_congr_hom
      (chosenCoend.condition (F.toProfunctor.compDiagram F.toProfunctorRev X Y.unop) g)
      (𝟙 (F.obj X), h)
    have hc : chosenCoend.ι (F.toProfunctor.compDiagram F.toProfunctorRev X Y.unop) d
        (g ≫ 𝟙 (F.obj X), h) =
      chosenCoend.ι (F.toProfunctor.compDiagram F.toProfunctorRev X Y.unop) d (g, h) :=
      congrArg (fun k ↦ chosenCoend.ι (F.toProfunctor.compDiagram F.toProfunctorRev X Y.unop) d
        (k, h)) (Category.comp_id g)
    exact h₁.trans (hcond.symm.trans hc)
  inv_hom_id := by
    ext u
    have h₁ := toProfunctorCompRevHomApp_ι F X Y (F.obj X) (𝟙 (F.obj X)) u
    exact h₁.trans (Category.comp_id u)

/-- Composing the companion profunctor `F.toProfunctor` with the conjoint profunctor
`F.toProfunctorRev` recovers the restriction of `Profunctor.id` along `(F, F)`. -/
def toProfunctorCompToProfunctorRevIso {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) :
    F.toProfunctor.comp F.toProfunctorRev ≅ (Profunctor.id (C := D)).whiskerLeft₂ F F :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (toProfunctorCompRevComponentIso F X)
      (fun {Y Y'} k ↦ by
        apply chosenCoend.hom_ext
        intro d
        ext ⟨g, h⟩
        have lhs := (congrArg (toProfunctorCompRevHomApp F X Y')
          (comp_obj_map_ι F.toProfunctor F.toProfunctorRev X k d g h)).trans
          (toProfunctorCompRevHomApp_ι F X Y' d g (F.map k.unop ≫ h))
        have rhs := congrArg (fun u ↦ F.map k.unop ≫ u)
          (toProfunctorCompRevHomApp_ι F X Y d g h)
        exact lhs.trans ((Category.assoc (F.map k.unop) h g).trans rhs.symm)))
    (fun {X X'} f ↦ by
      refine NatTrans.ext (funext fun Y ↦ ?_)
      apply chosenCoend.hom_ext
      intro d
      ext ⟨g, h⟩
      have lhs := (congrArg (toProfunctorCompRevHomApp F X' Y)
        (comp_map_app_ι F.toProfunctor F.toProfunctorRev f Y d g h)).trans
        (toProfunctorCompRevHomApp_ι F X' Y d (g ≫ F.map f) h)
      have rhs := congrArg (fun u ↦ u ≫ F.map f)
        (toProfunctorCompRevHomApp_ι F X Y d g h)
      exact lhs.trans ((Category.assoc h g (F.map f)).symm.trans rhs.symm))

@[simp]
lemma toProfunctorCompToProfunctorRevIso_hom_app_app_ι {C D : Type u}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D) (X : C) (Y : Cᵒᵖ)
    (d : D) (g : d ⟶ F.obj X) (h : F.obj Y.unop ⟶ d) :
    dsimp% ((F.toProfunctorCompToProfunctorRevIso.hom.app X).app Y)
        (chosenCoend.ι (F.toProfunctor.compDiagram F.toProfunctorRev X Y.unop) d (g, h)) =
      h ≫ g :=
  toProfunctorCompRevHomApp_ι F X Y d g h

@[simp]
lemma toProfunctorCompToProfunctorRevIso_inv_app_app_apply {C D : Type u}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D) (X : C) (Y : Cᵒᵖ)
    (u : F.obj Y.unop ⟶ F.obj X) :
    ((F.toProfunctorCompToProfunctorRevIso.inv.app X).app Y u) =
      chosenCoend.ι (F.toProfunctor.compDiagram F.toProfunctorRev X Y.unop)
        (F.obj X) (𝟙 (F.obj X), u) := by
  dsimp only [toProfunctorCompToProfunctorRevIso, toProfunctorCompRevComponentIso]
  rfl

end CompIso

section BicategoryAdjunction

/-- The unit 2-morphism of the adjunction `F.toProfunctor ⊣ F.toProfunctorRev` in `ProfCat`. -/
def toProfunctorAdjunctionUnit {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    Profunctor.id (C := C) ⟶ F.toProfunctor.comp F.toProfunctorRev :=
  unitMap F ≫ F.toProfunctorCompToProfunctorRevIso.inv

@[simp]
lemma toProfunctorAdjunctionUnit_app_app_apply {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    ((F.toProfunctorAdjunctionUnit.app X).app Y f) =
      chosenCoend.ι (F.toProfunctor.compDiagram F.toProfunctorRev X Y.unop)
        (F.obj X) (𝟙 (F.obj X), F.map f) := by
  dsimp only [toProfunctorAdjunctionUnit]
  exact (congrArg ((F.toProfunctorCompToProfunctorRevIso.inv.app X).app Y)
    (unitMap_app_app_apply F X Y f)).trans
    (toProfunctorCompToProfunctorRevIso_inv_app_app_apply F X Y (F.map f))

lemma toProfunctorAdjunctionUnit_comp_iso {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) :
    F.toProfunctorAdjunctionUnit ≫ F.toProfunctorCompToProfunctorRevIso.hom = unitMap F := by
  dsimp only [toProfunctorAdjunctionUnit]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def toProfunctorAdjCounitMap {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X Y : D) (c : C) :
    ((F.toProfunctorRev.compDiagram F.toProfunctor X Y).obj (op c)).obj c ⟶ (Y ⟶ X) :=
  ↾fun p : (F.obj c ⟶ X) × (Y ⟶ F.obj c) ↦ p.2 ≫ p.1

private lemma toProfunctorAdjCounitMap_condition {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X Y : D) ⦃c₁ c₂ : C⦄ (k : c₁ ⟶ c₂) :
    ((F.toProfunctorRev.compDiagram F.toProfunctor X Y).map k.op).app c₁ ≫
        toProfunctorAdjCounitMap F X Y c₁ =
      ((F.toProfunctorRev.compDiagram F.toProfunctor X Y).obj (op c₂)).map k ≫
        toProfunctorAdjCounitMap F X Y c₂ := by
  ext ⟨g, h⟩
  have hL : ((((F.toProfunctorRev.compDiagram F.toProfunctor X Y).map k.op).app c₁ ≫
      toProfunctorAdjCounitMap F X Y c₁) (g, h)) = h ≫ (F.map k ≫ g) := rfl
  have hR : ((((F.toProfunctorRev.compDiagram F.toProfunctor X Y).obj (op c₂)).map k ≫
      toProfunctorAdjCounitMap F X Y c₂) (g, h)) = (h ≫ F.map k) ≫ g := rfl
  exact hL.trans ((Category.assoc h (F.map k) g).symm.trans hR.symm)

private def toProfunctorAdjCounitApp {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X : D) (Y : Dᵒᵖ) :
    ((F.toProfunctorRev.comp F.toProfunctor).obj X).obj Y ⟶
      ((Profunctor.id (C := D)).obj X).obj Y :=
  chosenCoend.desc (toProfunctorAdjCounitMap F X Y.unop)
    (toProfunctorAdjCounitMap_condition F X Y.unop)

private lemma toProfunctorAdjCounitApp_ι {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X : D) (Y : Dᵒᵖ) (c : C) (g : F.obj c ⟶ X) (h : Y.unop ⟶ F.obj c) :
    toProfunctorAdjCounitApp F X Y
        (chosenCoend.ι (F.toProfunctorRev.compDiagram F.toProfunctor X Y.unop) c (g, h)) =
      h ≫ g := by
  rcases Y with ⟨Y⟩
  exact congrArg (fun φ ↦ φ (g, h)) (chosenCoend.ι_desc (toProfunctorAdjCounitMap F X Y)
    (toProfunctorAdjCounitMap_condition F X Y) c)

/-- The counit 2-morphism of the adjunction `F.toProfunctor ⊣ F.toProfunctorRev` in `ProfCat`. -/
def toProfunctorAdjunctionCounit {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    F.toProfunctorRev.comp F.toProfunctor ⟶ Profunctor.id (C := D) where
  app X :=
    { app Y := toProfunctorAdjCounitApp F X Y
      naturality Y Y' k := by
        apply chosenCoend.hom_ext
        intro c
        ext ⟨g, h⟩
        have lhs := (congrArg (toProfunctorAdjCounitApp F X Y')
          (comp_obj_map_ι F.toProfunctorRev F.toProfunctor X k c g h)).trans
          (toProfunctorAdjCounitApp_ι F X Y' c g (k.unop ≫ h))
        have rhs := congrArg (fun u ↦ k.unop ≫ u)
          (toProfunctorAdjCounitApp_ι F X Y c g h)
        exact lhs.trans ((Category.assoc k.unop h g).trans rhs.symm) }
  naturality X X' k := by
    refine NatTrans.ext (funext fun Y ↦ ?_)
    apply chosenCoend.hom_ext
    intro c
    ext ⟨g, h⟩
    have lhs := (congrArg (toProfunctorAdjCounitApp F X' Y)
      (comp_map_app_ι F.toProfunctorRev F.toProfunctor k Y c g h)).trans
      (toProfunctorAdjCounitApp_ι F X' Y c (g ≫ k) h)
    have rhs := congrArg (fun u ↦ u ≫ k)
      (toProfunctorAdjCounitApp_ι F X Y c g h)
    exact lhs.trans ((Category.assoc h g k).symm.trans rhs.symm)

@[simp]
lemma toProfunctorAdjunctionCounit_app_app_ι {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X : D) (Y : Dᵒᵖ) (c : C) (g : F.obj c ⟶ X) (h : Y.unop ⟶ F.obj c) :
    dsimp% ((F.toProfunctorAdjunctionCounit.app X).app Y)
        (chosenCoend.ι (F.toProfunctorRev.compDiagram F.toProfunctor X Y.unop) c (g, h)) =
      h ≫ g :=
  toProfunctorAdjCounitApp_ι F X Y c g h

private lemma leftZigzag_comp_rightUnitor {B : Type*} [Bicategory B] {a b : B}
    {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    Bicategory.leftZigzag η ε ≫ (ρ_ f).hom =
      (η ▷ f) ≫ (α_ f g f).hom ≫ (f ◁ ε) ≫ (ρ_ f).hom := by
  dsimp [Bicategory.leftZigzag]
  bicategory

private lemma rightZigzag_comp_leftUnitor {B : Type*} [Bicategory B] {a b : B}
    {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    Bicategory.rightZigzag η ε ≫ (λ_ g).hom =
      (g ◁ η) ≫ (α_ g f g).inv ≫ (ε ▷ g) ≫ (λ_ g).hom := by
  dsimp [Bicategory.rightZigzag]
  bicategory

private lemma toProfunctorAdjunction_left_triangle {C D : Type u} [Category.{u} C]
    [Category.{u} D] (F : C ⥤ D) :
    @Bicategory.leftZigzag ProfCat.{u, u} _ (ProfCat.of.{u, u} C) (ProfCat.of.{u, u} D)
        F.toProfunctor F.toProfunctorRev
        F.toProfunctorAdjunctionUnit F.toProfunctorAdjunctionCounit =
      (@Bicategory.leftUnitor ProfCat.{u, u} _ (ProfCat.of.{u, u} C) (ProfCat.of.{u, u} D)
          F.toProfunctor).hom ≫
        (@Bicategory.rightUnitor ProfCat.{u, u} _ (ProfCat.of.{u, u} C) (ProfCat.of.{u, u} D)
          F.toProfunctor).inv := by
  rw [Iso.eq_comp_inv]
  refine (leftZigzag_comp_rightUnitor (B := ProfCat.{u, u}) (a := ProfCat.of.{u, u} C)
    (b := ProfCat.of.{u, u} D) (f := F.toProfunctor) (g := F.toProfunctorRev)
    F.toProfunctorAdjunctionUnit F.toProfunctorAdjunctionCounit).trans ?_
  refine comp_hom_ext Profunctor.id F.toProfunctor fun X Y a f p ↦ ?_
  have s₁ := whiskerRight_app_app_ι F.toProfunctor F.toProfunctorAdjunctionUnit X Y a f p
  have s₂ := congrArg (fun z ↦ chosenCoend.ι ((F.toProfunctor.comp F.toProfunctorRev).compDiagram
      F.toProfunctor X Y.unop) a (z, p)) (toProfunctorAdjunctionUnit_app_app_apply F X (op a) f)
  have s₃ := congrArg (((F.toProfunctor.associator F.toProfunctorRev F.toProfunctor).hom.app
      X).app Y) (s₁.trans s₂)
  have s₄ := associator_hom_app_app_ι F.toProfunctor F.toProfunctorRev F.toProfunctor
    X Y (F.obj X) a (𝟙 (F.obj X)) (F.map f) p
  have s₅ := whiskerLeft_app_app_ι F.toProfunctor F.toProfunctorAdjunctionCounit X Y (F.obj X)
    (𝟙 (F.obj X))
    (chosenCoend.ι (F.toProfunctorRev.compDiagram F.toProfunctor (F.obj X) Y.unop) a (F.map f, p))
  have s₆ := congrArg (fun v ↦ chosenCoend.ι (F.toProfunctor.compDiagram Profunctor.id X Y.unop)
      (F.obj X) (𝟙 (F.obj X), v))
    (toProfunctorAdjunctionCounit_app_app_ι F (F.obj X) Y a (F.map f) p)
  have s₇ := congrArg ((F.toProfunctor.rightUnitor.hom.app X).app Y) (s₅.trans s₆)
  have s₈ := rightUnitor_hom_app_app_ι F.toProfunctor X Y (F.obj X) (𝟙 (F.obj X)) (p ≫ F.map f)
  have hmid : (F.toProfunctor.obj X).map (p ≫ F.map f).op (𝟙 (F.obj X)) = p ≫ F.map f :=
    Category.comp_id (p ≫ F.map f)
  have rhs := leftUnitor_hom_app_app_ι F.toProfunctor X Y a f p
  have h₄ := congrArg (((F.toProfunctor.whiskerLeft F.toProfunctorAdjunctionCounit).app X).app Y)
    (s₃.trans s₄)
  have h₅ := congrArg ((F.toProfunctor.rightUnitor.hom.app X).app Y) h₄
  exact h₅.trans (s₇.trans (s₈.trans (hmid.trans rhs.symm)))

private lemma toProfunctorAdjunction_right_triangle {C D : Type u} [Category.{u} C]
    [Category.{u} D] (F : C ⥤ D) :
    @Bicategory.rightZigzag ProfCat.{u, u} _ (ProfCat.of.{u, u} C) (ProfCat.of.{u, u} D)
        F.toProfunctor F.toProfunctorRev
        F.toProfunctorAdjunctionUnit F.toProfunctorAdjunctionCounit =
      (@Bicategory.rightUnitor ProfCat.{u, u} _ (ProfCat.of.{u, u} D) (ProfCat.of.{u, u} C)
          F.toProfunctorRev).hom ≫
        (@Bicategory.leftUnitor ProfCat.{u, u} _ (ProfCat.of.{u, u} D) (ProfCat.of.{u, u} C)
          F.toProfunctorRev).inv := by
  rw [Iso.eq_comp_inv]
  refine (rightZigzag_comp_leftUnitor (B := ProfCat.{u, u}) (a := ProfCat.of.{u, u} C)
    (b := ProfCat.of.{u, u} D) (f := F.toProfunctor) (g := F.toProfunctorRev)
    F.toProfunctorAdjunctionUnit F.toProfunctorAdjunctionCounit).trans ?_
  refine comp_hom_ext F.toProfunctorRev Profunctor.id fun X Y c p g ↦ ?_
  have s₁ := whiskerLeft_app_app_ι F.toProfunctorRev F.toProfunctorAdjunctionUnit X Y c p g
  have s₂ := congrArg (fun z ↦ chosenCoend.ι (F.toProfunctorRev.compDiagram
      (F.toProfunctor.comp F.toProfunctorRev) X Y.unop) c (p, z))
    (toProfunctorAdjunctionUnit_app_app_apply F c Y g)
  have s₃ := congrArg (((F.toProfunctorRev.associator F.toProfunctor
      F.toProfunctorRev).inv.app X).app Y) (s₁.trans s₂)
  have s₄ := associator_inv_app_app_ι F.toProfunctorRev F.toProfunctor F.toProfunctorRev
    X Y c (F.obj c) p (𝟙 (F.obj c)) (F.map g)
  have s₅ := whiskerRight_app_app_ι F.toProfunctorRev F.toProfunctorAdjunctionCounit X Y (F.obj c)
    (chosenCoend.ι (F.toProfunctorRev.compDiagram F.toProfunctor X (F.obj c)) c
      (p, 𝟙 (F.obj c))) (F.map g)
  have s₆ := congrArg (fun u ↦ chosenCoend.ι (Profunctor.id.compDiagram F.toProfunctorRev X
      Y.unop) (F.obj c) (u, F.map g))
    (toProfunctorAdjunctionCounit_app_app_ι F X (op (F.obj c)) c p (𝟙 (F.obj c)))
  have s₇ := congrArg ((F.toProfunctorRev.leftUnitor.hom.app X).app Y) (s₅.trans s₆)
  have s₈ := leftUnitor_hom_app_app_ι F.toProfunctorRev X Y (F.obj c) (𝟙 (F.obj c) ≫ p)
    (F.map g)
  have hmid : (F.toProfunctorRev.map (𝟙 (F.obj c) ≫ p)).app Y (F.map g) = F.map g ≫ p :=
    congrArg (fun h ↦ F.map g ≫ h) (Category.id_comp p)
  have rhs := rightUnitor_hom_app_app_ι F.toProfunctorRev X Y c p g
  have h₄ := congrArg (((Profunctor.whiskerRight F.toProfunctorRev
      F.toProfunctorAdjunctionCounit).app X).app Y) (s₃.trans s₄)
  have h₅ := congrArg ((F.toProfunctorRev.leftUnitor.hom.app X).app Y) h₄
  exact h₅.trans (s₇.trans (s₈.trans (hmid.trans rhs.symm)))

/-- For any functor `F : C ⥤ D`, `F.toProfunctor` is left adjoint to `F.toProfunctorRev` in the
profunctor bicategory `ProfCat.{u, u}`; thus `F.toProfunctor` is the companion and
`F.toProfunctorRev` is the conjoint of `F`. -/
def toProfunctorAdjunction {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    @Bicategory.Adjunction ProfCat.{u, u} _ (ProfCat.of.{u, u} C) (ProfCat.of.{u, u} D)
      F.toProfunctor F.toProfunctorRev where
  unit := F.toProfunctorAdjunctionUnit
  counit := F.toProfunctorAdjunctionCounit
  left_triangle := toProfunctorAdjunction_left_triangle F
  right_triangle := toProfunctorAdjunction_right_triangle F

@[simp]
lemma toProfunctorAdjunction_unit {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    F.toProfunctorAdjunction.unit = F.toProfunctorAdjunctionUnit := by
  dsimp only [toProfunctorAdjunction]

@[simp]
lemma toProfunctorAdjunction_counit {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    F.toProfunctorAdjunction.counit = F.toProfunctorAdjunctionCounit := by
  dsimp only [toProfunctorAdjunction]

end BicategoryAdjunction

end Functor

namespace Profunctor

section FullFaithful

/-- The framed unit cell `unitMap F` is an isomorphism if and only if `F` is full and
faithful. -/
theorem isIso_unitMap_iff {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) :
    IsIso (unitMap F) ↔ F.Full ∧ F.Faithful := by
  have heq : ∀ X Y : C, (⇑(ConcreteCategory.hom (((unitMap F).app X).app (op Y)))) =
      (fun f : Y ⟶ X ↦ F.map f) := fun X Y ↦ funext fun f ↦ unitMap_app_app_apply F X (op Y) f
  constructor
  · intro h
    have hbij : ∀ X Y : C, Function.Bijective (fun f : Y ⟶ X ↦ F.map f) := by
      intro X Y
      have hx := (NatTrans.isIso_iff_isIso_app (unitMap F)).mp h X
      have hy := (NatTrans.isIso_iff_isIso_app ((unitMap F).app X)).mp hx (op Y)
      rw [← heq X Y]
      exact (isIso_iff_bijective (((unitMap F).app X).app (op Y))).mp hy
    exact ⟨⟨fun {Y X} f ↦ (hbij X Y).2 f⟩, ⟨fun {Y X} f g hfg ↦ (hbij X Y).1 hfg⟩⟩
  · rintro ⟨hfull, hfaith⟩
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    rw [NatTrans.isIso_iff_isIso_app]
    intro Y
    rcases Y with ⟨Y⟩
    rw [isIso_iff_bijective, heq X Y]
    exact ⟨fun f g h ↦ hfaith.map_injective h, fun g ↦ hfull.map_surjective g⟩

/-- The framed unit cell `unitMap F` is an isomorphism if and only if `F` admits a
`Functor.FullyFaithful` witness. -/
theorem isIso_unitMap_iff_nonempty_fullyFaithful {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) :
    IsIso (unitMap F) ↔ Nonempty F.FullyFaithful := by
  rw [isIso_unitMap_iff]
  exact ⟨fun ⟨hfull, hfaith⟩ ↦ ⟨@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ F hfull hfaith⟩,
    fun ⟨h⟩ ↦ ⟨h.full, h.faithful⟩⟩

end FullFaithful

end Profunctor

namespace Functor

section FullFaithful

/-- The unit of the profunctor adjunction `F.toProfunctor ⊣ F.toProfunctorRev` in `ProfCat` is
an isomorphism if and only if `F` is full and faithful. -/
theorem isIso_toProfunctorAdjunction_unit_iff {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) :
    IsIso F.toProfunctorAdjunction.unit ↔ F.Full ∧ F.Faithful := by
  rw [toProfunctorAdjunction_unit]
  have hiff : IsIso (F.toProfunctorAdjunctionUnit :
        Profunctor.id (C := C) ⟶ F.toProfunctor.comp F.toProfunctorRev) ↔
      IsIso (unitMap F) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← F.toProfunctorAdjunctionUnit_comp_iso]
      exact IsIso.comp_isIso
    · dsimp only [toProfunctorAdjunctionUnit]
      exact IsIso.comp_isIso
  exact hiff.trans (Profunctor.isIso_unitMap_iff F)

/-- The unit of the profunctor adjunction `F.toProfunctor ⊣ F.toProfunctorRev` in `ProfCat` is
an isomorphism if and only if `F` admits a `Functor.FullyFaithful` witness. -/
theorem isIso_toProfunctorAdjunction_unit_iff_nonempty_fullyFaithful {C D : Type u}
    [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    IsIso F.toProfunctorAdjunction.unit ↔ Nonempty F.FullyFaithful := by
  rw [isIso_toProfunctorAdjunction_unit_iff]
  exact ⟨fun ⟨hfull, hfaith⟩ ↦ ⟨@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ F hfull hfaith⟩,
    fun ⟨h⟩ ↦ ⟨h.full, h.faithful⟩⟩

end FullFaithful

end Functor

end CategoryTheory
