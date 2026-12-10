/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The strict 2-category of pseudo double categories

`DblCat` bundles pseudo double categories with four independent universes. Its 1-morphisms
are pseudo double functors and its 2-morphisms are tight transformations. Composition of
functors is strictly associative and unital; the coherence isomorphisms are the transports
of these equalities. This allows Mathlib's bicategorical adjunction and equivalence APIs to
be applied to double categories.

The construction uses the whiskering and coherence laws of `PseudoDoubleFunctor`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Proposition 6.17 and the following paragraph.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory

/-- Bundled pseudo double categories, with pseudo double functors as morphisms. -/
structure DblCat where
  /-- The type of objects. -/
  Obj : Type u
  /-- The category of objects and tight arrows. -/
  [category : Category.{v} Obj]
  /-- The loose arrows, framed cells, and lawful pseudo double category structure. -/
  [pseudoDoubleCategory : PseudoDoubleCategory.{u, v, w, x} Obj]

namespace DblCat

instance : CoeSort DblCat.{u, v, w, x} (Type u) := ⟨Obj⟩
attribute [instance] category pseudoDoubleCategory

/-- Bundle a pseudo double category with its given structure. -/
-- Exposed so consumers can recover `D` and its category and double category instances from `of D`.
@[expose, implicit_reducible]
def of (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] :
    DblCat.{u, v, w, x} := ⟨D⟩

@[simp]
theorem coe_of (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] :
    ((of D : DblCat.{u, v, w, x}) : Type u) = D := (rfl)

instance categoryStruct : CategoryStruct DblCat.{u, v, w, x} where
  Hom D E := PseudoDoubleFunctor D E
  id D := PseudoDoubleFunctor.id D
  comp F G := F.comp G

/-- The hom-category consists of pseudo double functors and tight transformations. -/
instance homCategory (D E : DblCat.{u, v, w, x}) : Category (D ⟶ E) :=
  PseudoDoubleFunctor.category

private theorem whiskerLeft_eqToHom {D E K : DblCat.{u, v, w, x}} (F : D ⟶ E)
    {G H : E ⟶ K} (h : G = H) :
    PseudoDoubleFunctor.whiskerLeft F (eqToHom h) = eqToHom (congrArg F.comp h) := by
  subst h
  exact PseudoDoubleFunctor.whiskerLeft_id F G

private theorem eqToHom_whiskerRight {D E K : DblCat.{u, v, w, x}} {F G : D ⟶ E}
    (h : F = G) (H : E ⟶ K) :
    PseudoDoubleFunctor.whiskerRight (eqToHom h) H = eqToHom (congrArg (fun F ↦ F.comp H) h) := by
  subst h
  exact PseudoDoubleFunctor.id_whiskerRight F H

/-- The bicategory of pseudo double categories and tight transformations. -/
instance bicategory : Bicategory DblCat.{u, v, w, x} where
  homCategory := homCategory
  whiskerLeft {_ _ _} F {_ _} τ := PseudoDoubleFunctor.whiskerLeft F τ
  whiskerRight {_ _ _} {_ _} τ H := PseudoDoubleFunctor.whiskerRight τ H
  associator F G H := eqToIso (PseudoDoubleFunctor.comp_assoc F G H)
  leftUnitor F := eqToIso (PseudoDoubleFunctor.id_comp F)
  rightUnitor F := eqToIso (PseudoDoubleFunctor.comp_id F)
  whiskerLeft_id := PseudoDoubleFunctor.whiskerLeft_id
  whiskerLeft_comp := PseudoDoubleFunctor.whiskerLeft_comp
  id_whiskerLeft τ := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (PseudoDoubleFunctor.whiskerLeft_id_comp τ)
  comp_whiskerLeft {_ _ _ _} F G {_ _} τ := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (PseudoDoubleFunctor.whiskerLeft_comp_assoc F G τ)
  id_whiskerRight := PseudoDoubleFunctor.id_whiskerRight
  comp_whiskerRight := PseudoDoubleFunctor.comp_whiskerRight
  whiskerRight_id τ := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (PseudoDoubleFunctor.whiskerRight_comp_id τ)
  whiskerRight_comp τ G H := by
    exact (Iso.eq_inv_comp (eqToIso _)).2
      (PseudoDoubleFunctor.whiskerRight_comp_assoc τ G H).symm
  whisker_assoc {_ _ _ _} F {_ _} τ H := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (PseudoDoubleFunctor.whisker_assoc F τ H)
  whisker_exchange τ σ := (PseudoDoubleFunctor.whisker_exchange τ σ).symm
  pentagon F G H K := by
    dsimp only [eqToIso.hom]
    rw [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  triangle F G := by
    dsimp only [eqToIso.hom]
    rw [whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Double functor composition is strictly associative and unital. -/
instance strict : Bicategory.Strict DblCat.{u, v, w, x} where
  id_comp F := PseudoDoubleFunctor.id_comp F
  comp_id F := PseudoDoubleFunctor.comp_id F
  assoc F G H := PseudoDoubleFunctor.comp_assoc F G H
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

@[simp]
theorem id_def (D : DblCat.{u, v, w, x}) :
    (𝟙 D : D ⟶ D) = PseudoDoubleFunctor.id D := (rfl)

@[simp]
theorem comp_def {D E K : DblCat.{u, v, w, x}} (F : D ⟶ E) (G : E ⟶ K) :
    F ≫ G = F.comp G := (rfl)

@[simp]
theorem whiskerLeft_def {D E K : DblCat.{u, v, w, x}} (F : D ⟶ E)
    {G H : E ⟶ K} (τ : G ⟶ H) :
    Bicategory.whiskerLeft F τ = PseudoDoubleFunctor.whiskerLeft F τ := (rfl)

@[simp]
theorem whiskerRight_def {D E K : DblCat.{u, v, w, x}} {F G : D ⟶ E}
    (τ : F ⟶ G) (H : E ⟶ K) :
    Bicategory.whiskerRight τ H = PseudoDoubleFunctor.whiskerRight τ H := (rfl)

end DblCat

end TauCeti
