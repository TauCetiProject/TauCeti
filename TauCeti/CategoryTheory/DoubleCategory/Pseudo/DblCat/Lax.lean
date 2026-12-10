/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# The strict 2-category of lax double functors

`DblCatLax` has pseudo double categories as objects, lax double functors as
1-morphisms, and tight transformations as 2-morphisms. Its strict bicategory structure
makes bicategorical adjunctions and equivalences available for lax double functors.
The strict 2-functor `DblCat.toLax` retains objects and tight transformations while
forgetting invertibility of the comparison cells of pseudo double functors. This embedding
is fully faithful on each hom-category.

The construction follows `DblCat`, using the lax whiskering and coherence API.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Proposition 6.17 and the following paragraph.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory

/-- Bundled pseudo double categories, with lax double functors as morphisms. -/
@[ext]
structure DblCatLax where
  /-- The underlying bundled pseudo double category. -/
  toDblCat : DblCat.{u, v, w, x}

namespace DblCatLax

instance : CoeSort DblCatLax.{u, v, w, x} (Type u) := ⟨fun D => D.toDblCat⟩

instance category (D : DblCatLax.{u, v, w, x}) : Category.{v} D := D.toDblCat.category

instance pseudoDoubleCategory (D : DblCatLax.{u, v, w, x}) :
    PseudoDoubleCategory.{u, v, w, x} D := D.toDblCat.pseudoDoubleCategory

/-- Bundle a pseudo double category as an object of the lax double-functor 2-category. -/
-- Exposed so the object type and its category structures can be recovered from `of D`.
@[expose, implicit_reducible]
def of (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] :
    DblCatLax.{u, v, w, x} := ⟨DblCat.of D⟩

@[simp]
theorem of_coe (D : DblCatLax.{u, v, w, x}) : of D = D := (rfl)

@[simp]
theorem toDblCat_of (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] :
    (of D : DblCatLax.{u, v, w, x}).toDblCat = DblCat.of D := (rfl)

instance categoryStruct : CategoryStruct DblCatLax.{u, v, w, x} where
  Hom D E := LaxDoubleFunctor D E
  id D := LaxDoubleFunctor.id D
  comp F G := F.comp G

/-- The hom-category consists of lax double functors and tight transformations. -/
instance homCategory (D E : DblCatLax.{u, v, w, x}) : Category (D ⟶ E) :=
  LaxTightTrans.category

/-- The bicategory of pseudo double categories, lax double functors, and tight transformations. -/
instance bicategory : Bicategory DblCatLax.{u, v, w, x} where
  homCategory := homCategory
  whiskerLeft {_ _ _} F {_ _} τ := LaxTightTrans.whiskerLeft F τ
  whiskerRight {_ _ _} {_ _} τ H := LaxTightTrans.whiskerRight τ H
  associator F G H := eqToIso (LaxDoubleFunctor.comp_assoc F G H)
  leftUnitor F := eqToIso (LaxDoubleFunctor.id_comp F)
  rightUnitor F := eqToIso (LaxDoubleFunctor.comp_id F)
  whiskerLeft_id := LaxTightTrans.whiskerLeft_id
  whiskerLeft_comp := LaxTightTrans.whiskerLeft_comp
  id_whiskerLeft τ := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (LaxTightTrans.whiskerLeft_id_comp τ)
  comp_whiskerLeft {_ _ _ _} F G {_ _} τ := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (LaxTightTrans.whiskerLeft_comp_assoc F G τ)
  id_whiskerRight := LaxTightTrans.id_whiskerRight
  comp_whiskerRight := LaxTightTrans.comp_whiskerRight
  whiskerRight_id τ := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (LaxTightTrans.whiskerRight_comp_id τ)
  whiskerRight_comp τ G H := by
    exact (Iso.eq_inv_comp (eqToIso _)).2
      (LaxTightTrans.whiskerRight_comp_assoc τ G H).symm
  whisker_assoc {_ _ _ _} F {_ _} τ H := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (LaxTightTrans.whisker_assoc F τ H)
  whisker_exchange τ σ := (LaxTightTrans.whisker_exchange τ σ).symm
  pentagon F G H K := by
    dsimp only [eqToIso.hom]
    rw [LaxTightTrans.eqToHom_whiskerRight, LaxTightTrans.whiskerLeft_eqToHom]
    simp only [eqToHom_trans]
  triangle F G := by
    dsimp only [eqToIso.hom]
    rw [LaxTightTrans.whiskerLeft_eqToHom, LaxTightTrans.eqToHom_whiskerRight]
    simp only [eqToHom_trans]

/-- Double functor composition is strictly associative and unital. -/
instance strict : Bicategory.Strict DblCatLax.{u, v, w, x} where
  id_comp F := LaxDoubleFunctor.id_comp F
  comp_id F := LaxDoubleFunctor.comp_id F
  assoc F G H := LaxDoubleFunctor.comp_assoc F G H
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

@[simp]
theorem id_def (D : DblCatLax.{u, v, w, x}) :
    (𝟙 D : D ⟶ D) = LaxDoubleFunctor.id D := (rfl)

@[simp]
theorem comp_def {D E K : DblCatLax.{u, v, w, x}} (F : D ⟶ E) (G : E ⟶ K) :
    F ≫ G = F.comp G := (rfl)

@[simp]
theorem whiskerLeft_def {D E K : DblCatLax.{u, v, w, x}} (F : D ⟶ E)
    {G H : E ⟶ K} (τ : G ⟶ H) :
    Bicategory.whiskerLeft F τ = LaxTightTrans.whiskerLeft F τ := (rfl)

@[simp]
theorem whiskerRight_def {D E K : DblCatLax.{u, v, w, x}} {F G : D ⟶ E}
    (τ : F ⟶ G) (H : E ⟶ K) :
    Bicategory.whiskerRight τ H = LaxTightTrans.whiskerRight τ H := (rfl)

end DblCatLax

namespace DblCat

/-- The strict 2-functor viewing pseudo double functors as lax double functors. -/
-- Exposed so the endpoint objects and double functors of mapped tight transformations compute.
@[expose]
def toLax : StrictPseudofunctor DblCat.{u, v, w, x} DblCatLax.{u, v, w, x} :=
  StrictPseudofunctor.mk''
    { obj D := ⟨D⟩
      map F := F.toLax
      map₂ τ := τ
      map₂_id F := rfl
      map₂_comp τ σ := rfl
      map_id D := PseudoDoubleFunctor.id_toLax
      map_comp F G := PseudoDoubleFunctor.comp_toLax F G
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        exact PseudoDoubleFunctor.whiskerLeft_eq_lax F τ
      map₂_whisker_right τ H := by
        exact PseudoDoubleFunctor.whiskerRight_eq_lax τ H }

@[simp]
theorem toLax_obj (D : DblCat.{u, v, w, x}) : toLax.obj D = ⟨D⟩ := (rfl)

@[simp]
theorem toLax_map {D E : DblCat.{u, v, w, x}} (F : D ⟶ E) :
    toLax.map F = F.toLax := (rfl)

@[simp]
theorem toLax_map₂ {D E : DblCat.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    toLax.map₂ τ = τ := (rfl)

@[simp]
theorem toLax_mapFunctor (D E : DblCat.{u, v, w, x}) :
    toLax.mapFunctor D E = PseudoDoubleFunctor.toLaxFunctor D E := (rfl)

/-- Forgetting to lax double functors is locally full. -/
instance (D E : DblCat.{u, v, w, x}) : (toLax.mapFunctor D E).Full :=
  (PseudoDoubleFunctor.fullyFaithfulToLaxFunctor D E).full

/-- Forgetting to lax double functors is locally faithful. -/
instance (D E : DblCat.{u, v, w, x}) : (toLax.mapFunctor D E).Faithful :=
  (PseudoDoubleFunctor.fullyFaithfulToLaxFunctor D E).faithful

end DblCat

end TauCeti
