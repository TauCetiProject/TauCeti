/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# The strict 2-category of oplax double functors

`DblCatOplax` has pseudo double categories as objects, oplax double functors as
1-morphisms, and tight transformations as 2-morphisms. Its strict bicategory structure
makes bicategorical adjunctions and equivalences available for oplax double functors.
The strict 2-functor `DblCat.toOplax` retains objects and tight transformations while
forgetting invertibility of the comparison cells of pseudo double functors. This embedding
is fully faithful on each hom-category.

The construction follows `DblCat`, using the oplax whiskering and coherence API.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Proposition 6.17 and the following paragraph.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory

/-- Bundled pseudo double categories, with oplax double functors as morphisms. -/
@[ext]
structure DblCatOplax where
  /-- The underlying bundled pseudo double category. -/
  toDblCat : DblCat.{u, v, w, x}

namespace DblCatOplax

instance : CoeSort DblCatOplax.{u, v, w, x} (Type u) := ⟨fun D => D.toDblCat⟩

instance category (D : DblCatOplax.{u, v, w, x}) : Category.{v} D := D.toDblCat.category

instance pseudoDoubleCategory (D : DblCatOplax.{u, v, w, x}) :
    PseudoDoubleCategory.{u, v, w, x} D := D.toDblCat.pseudoDoubleCategory

/-- Bundle a pseudo double category as an object of the oplax double-functor 2-category. -/
-- Exposed so the object type and its category structures can be recovered from `of D`.
@[expose, implicit_reducible]
def of (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] :
    DblCatOplax.{u, v, w, x} := ⟨DblCat.of D⟩

@[simp]
theorem of_coe (D : DblCatOplax.{u, v, w, x}) : of D = D := (rfl)

@[simp]
theorem toDblCat_of (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] :
    (of D : DblCatOplax.{u, v, w, x}).toDblCat = DblCat.of D := (rfl)

instance categoryStruct : CategoryStruct DblCatOplax.{u, v, w, x} where
  Hom D E := OplaxDoubleFunctor D E
  id D := OplaxDoubleFunctor.id D
  comp F G := F.comp G

/-- The hom-category consists of oplax double functors and tight transformations. -/
instance homCategory (D E : DblCatOplax.{u, v, w, x}) : Category (D ⟶ E) :=
  OplaxTightTrans.category

/-- The bicategory of pseudo double categories, oplax double functors, and tight transformations. -/
instance bicategory : Bicategory DblCatOplax.{u, v, w, x} where
  homCategory := homCategory
  whiskerLeft {_ _ _} F {_ _} τ := OplaxTightTrans.whiskerLeft F τ
  whiskerRight {_ _ _} {_ _} τ H := OplaxTightTrans.whiskerRight τ H
  associator F G H := eqToIso (OplaxDoubleFunctor.comp_assoc F G H)
  leftUnitor F := eqToIso (OplaxDoubleFunctor.id_comp F)
  rightUnitor F := eqToIso (OplaxDoubleFunctor.comp_id F)
  whiskerLeft_id := OplaxTightTrans.whiskerLeft_id
  whiskerLeft_comp := OplaxTightTrans.whiskerLeft_comp
  id_whiskerLeft τ := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (OplaxTightTrans.whiskerLeft_id_comp τ)
  comp_whiskerLeft {_ _ _ _} F G {_ _} τ := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (OplaxTightTrans.whiskerLeft_comp_assoc F G τ)
  id_whiskerRight := OplaxTightTrans.id_whiskerRight
  comp_whiskerRight := OplaxTightTrans.comp_whiskerRight
  whiskerRight_id τ := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (OplaxTightTrans.whiskerRight_comp_id τ)
  whiskerRight_comp τ G H := by
    exact (Iso.eq_inv_comp (eqToIso _)).2
      (OplaxTightTrans.whiskerRight_comp_assoc τ G H).symm
  whisker_assoc {_ _ _ _} F {_ _} τ H := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (eqToIso _)).2
      (OplaxTightTrans.whisker_assoc F τ H)
  whisker_exchange τ σ := (OplaxTightTrans.whisker_exchange τ σ).symm
  pentagon F G H K := by
    dsimp only [eqToIso.hom]
    rw [OplaxTightTrans.eqToHom_whiskerRight, OplaxTightTrans.whiskerLeft_eqToHom]
    simp only [eqToHom_trans]
  triangle F G := by
    dsimp only [eqToIso.hom]
    rw [OplaxTightTrans.whiskerLeft_eqToHom, OplaxTightTrans.eqToHom_whiskerRight]
    simp only [eqToHom_trans]

/-- Double functor composition is strictly associative and unital. -/
instance strict : Bicategory.Strict DblCatOplax.{u, v, w, x} where
  id_comp F := OplaxDoubleFunctor.id_comp F
  comp_id F := OplaxDoubleFunctor.comp_id F
  assoc F G H := OplaxDoubleFunctor.comp_assoc F G H
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

@[simp]
theorem id_def (D : DblCatOplax.{u, v, w, x}) :
    (𝟙 D : D ⟶ D) = OplaxDoubleFunctor.id D := (rfl)

@[simp]
theorem comp_def {D E K : DblCatOplax.{u, v, w, x}} (F : D ⟶ E) (G : E ⟶ K) :
    F ≫ G = F.comp G := (rfl)

@[simp]
theorem whiskerLeft_def {D E K : DblCatOplax.{u, v, w, x}} (F : D ⟶ E)
    {G H : E ⟶ K} (τ : G ⟶ H) :
    Bicategory.whiskerLeft F τ = OplaxTightTrans.whiskerLeft F τ := (rfl)

@[simp]
theorem whiskerRight_def {D E K : DblCatOplax.{u, v, w, x}} {F G : D ⟶ E}
    (τ : F ⟶ G) (H : E ⟶ K) :
    Bicategory.whiskerRight τ H = OplaxTightTrans.whiskerRight τ H := (rfl)

end DblCatOplax

namespace DblCat

/-- The strict 2-functor viewing pseudo double functors as oplax double functors. -/
-- Exposed so the endpoint objects and double functors of mapped tight transformations compute.
@[expose]
def toOplax : StrictPseudofunctor DblCat.{u, v, w, x} DblCatOplax.{u, v, w, x} :=
  StrictPseudofunctor.mk''
    { obj D := ⟨D⟩
      map F := F.toOplax
      map₂ τ := PseudoDoubleFunctor.tightTransToOplax τ
      map₂_id F := PseudoDoubleFunctor.tightTransToOplax_id F
      map₂_comp τ σ := PseudoDoubleFunctor.tightTransToOplax_comp τ σ
      map_id D := PseudoDoubleFunctor.id_toOplax
      map_comp F G := PseudoDoubleFunctor.comp_toOplax F G
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        exact PseudoDoubleFunctor.tightTransToOplax_whiskerLeft F τ
      map₂_whisker_right τ H := by
        exact PseudoDoubleFunctor.tightTransToOplax_whiskerRight τ H }

@[simp]
theorem toOplax_obj (D : DblCat.{u, v, w, x}) : toOplax.obj D = ⟨D⟩ := (rfl)

@[simp]
theorem toOplax_map {D E : DblCat.{u, v, w, x}} (F : D ⟶ E) :
    toOplax.map F = F.toOplax := (rfl)

@[simp]
theorem toOplax_map₂ {D E : DblCat.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    toOplax.map₂ τ = PseudoDoubleFunctor.tightTransToOplax τ := (rfl)

/-- Forgetting to oplax double functors is locally fully faithful, with preimage given by
`PseudoDoubleFunctor.tightTransOfOplax`. -/
def fullyFaithfulToOplaxMapFunctor (D E : DblCat.{u, v, w, x}) :
    (toOplax.mapFunctor D E).FullyFaithful where
  preimage τ := PseudoDoubleFunctor.tightTransOfOplax τ
  map_preimage {F G} τ := by
    change OplaxTightTrans F.toOplax G.toOplax at τ
    rw [PrelaxFunctor.mapFunctor_map, toOplax_map₂,
      ← PseudoDoubleFunctor.tightTransEquivOplax_apply,
      ← PseudoDoubleFunctor.tightTransEquivOplax_symm_apply]
    exact (PseudoDoubleFunctor.tightTransEquivOplax (F := F) (G := G)).apply_symm_apply τ
  preimage_map {F G} τ := by
    rw [PrelaxFunctor.mapFunctor_map, toOplax_map₂,
      ← PseudoDoubleFunctor.tightTransEquivOplax_apply,
      ← PseudoDoubleFunctor.tightTransEquivOplax_symm_apply]
    exact (PseudoDoubleFunctor.tightTransEquivOplax (F := F) (G := G)).symm_apply_apply τ

@[simp]
theorem fullyFaithfulToOplaxMapFunctor_preimage {D E : DblCat.{u, v, w, x}}
    {F G : D ⟶ E}
    (τ : (toOplax.mapFunctor D E).obj F ⟶ (toOplax.mapFunctor D E).obj G) :
    (fullyFaithfulToOplaxMapFunctor D E).preimage τ =
      PseudoDoubleFunctor.tightTransOfOplax τ := (rfl)

/-- Forgetting to oplax double functors is locally full. -/
instance (D E : DblCat.{u, v, w, x}) : (toOplax.mapFunctor D E).Full :=
  (fullyFaithfulToOplaxMapFunctor D E).full

/-- Forgetting to oplax double functors is locally faithful. -/
instance (D E : DblCat.{u, v, w, x}) : (toOplax.mapFunctor D E).Faithful :=
  (fullyFaithfulToOplaxMapFunctor D E).faithful

end DblCat

end TauCeti
