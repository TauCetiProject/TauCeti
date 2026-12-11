/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import Mathlib.CategoryTheory.Bicategory.CatEnriched

/-!
# The strict 2-category of lax double functors

`DblCatLax` has pseudo double categories as objects, lax double functors as
1-morphisms, and tight transformations as 2-morphisms. Its strict bicategory structure
makes bicategorical adjunctions and equivalences available for lax double functors.
The strict 2-functor `DblCat.toLax` retains objects and tight transformations while
forgetting invertibility of the comparison cells of pseudo double functors. This embedding
is fully faithful on each hom-category.

Mathlib's `CatEnriched` construction supplies `Bicategory` and `Bicategory.Strict` from the
lax hom-categories and horizontal composition, matching `DblCat`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Proposition 6.8 and the following paragraph
  ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Proposition 6.17).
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

/-- Lax hom-categories, enriched over `Cat` by horizontal composition of tight
transformations. -/
instance enrichedCategory :
    EnrichedCategory Cat.{max u v w x, max u v w x} DblCatLax.{u, v, w, x} where
  Hom D E := Cat.of (LaxDoubleFunctor D E)
  id D := (Cat.fromChosenTerminalEquiv.symm (LaxDoubleFunctor.id D)).toCatHom
  comp _ _ _ :=
    ({ obj p := p.1.comp p.2
       map f := LaxTightTrans.hcomp f.1 f.2
       map_id p := by simp [LaxTightTrans.hcomp_def]
       map_comp f g := LaxTightTrans.hcomp_comp f.1 g.1 f.2 g.2 } :
      LaxDoubleFunctor _ _ × LaxDoubleFunctor _ _ ⥤ LaxDoubleFunctor _ _).toCatHom
  id_comp D E := Cat.Hom.ext <| CategoryTheory.Functor.ext
    (fun (F : LaxDoubleFunctor D E) ↦ LaxDoubleFunctor.id_comp F)
    fun (F G : LaxDoubleFunctor D E) τ ↦ by
      -- Compute Cat's terminal-category insertion and hom-category composition on 2-cells.
      change LaxTightTrans.hcomp (𝟙 (LaxDoubleFunctor.id D)) τ =
        eqToHom (LaxDoubleFunctor.id_comp F) ≫ τ ≫ eqToHom (LaxDoubleFunctor.id_comp G).symm
      rw [LaxTightTrans.id_hcomp, ← Category.assoc]
      exact (Iso.eq_comp_inv (eqToIso (LaxDoubleFunctor.id_comp G))).2
        (LaxTightTrans.whiskerLeft_id_comp τ)
  comp_id D E := Cat.Hom.ext <| CategoryTheory.Functor.ext
    (fun (F : LaxDoubleFunctor D E) ↦ LaxDoubleFunctor.comp_id F)
    fun (F G : LaxDoubleFunctor D E) τ ↦ by
      -- Compute Cat's terminal-category insertion and hom-category composition on 2-cells.
      change LaxTightTrans.hcomp τ (𝟙 (LaxDoubleFunctor.id E)) =
        eqToHom (LaxDoubleFunctor.comp_id F) ≫ τ ≫ eqToHom (LaxDoubleFunctor.comp_id G).symm
      rw [LaxTightTrans.hcomp_id, ← Category.assoc]
      exact (Iso.eq_comp_inv (eqToIso (LaxDoubleFunctor.comp_id G))).2
        (LaxTightTrans.whiskerRight_comp_id τ)
  assoc D E K L := Cat.Hom.ext <| CategoryTheory.Functor.ext
    (fun (p : LaxDoubleFunctor D E × (LaxDoubleFunctor E K × LaxDoubleFunctor K L)) ↦
      LaxDoubleFunctor.comp_assoc p.1 p.2.1 p.2.2)
    fun (p q : LaxDoubleFunctor D E × (LaxDoubleFunctor E K × LaxDoubleFunctor K L)) f ↦ by
      -- Compute Cat's product associator and horizontal composition functors on 2-cells.
      change LaxTightTrans.hcomp (LaxTightTrans.hcomp f.1 f.2.1) f.2.2 =
        eqToHom (LaxDoubleFunctor.comp_assoc p.1 p.2.1 p.2.2) ≫
          LaxTightTrans.hcomp f.1 (LaxTightTrans.hcomp f.2.1 f.2.2) ≫
          eqToHom (LaxDoubleFunctor.comp_assoc q.1 q.2.1 q.2.2).symm
      rw [← Category.assoc]
      exact (Iso.eq_comp_inv (eqToIso (LaxDoubleFunctor.comp_assoc q.1 q.2.1 q.2.2))).2
        (LaxTightTrans.hcomp_assoc f.1 f.2.1 f.2.2)

/-- The bicategory of pseudo double categories, lax double functors, and tight transformations. -/
instance bicategory : Bicategory DblCatLax.{u, v, w, x} :=
  -- Keep functor and hom-category projections computable.
  { (inferInstanceAs (Bicategory (CatEnriched DblCatLax.{u, v, w, x})) :
      Bicategory DblCatLax.{u, v, w, x}) with
    toCategoryStruct := categoryStruct
    homCategory := homCategory }

/-- Double functor composition is strictly associative and unital. -/
instance strict : Bicategory.Strict DblCatLax.{u, v, w, x} :=
  inferInstanceAs (Bicategory.Strict (CatEnriched DblCatLax.{u, v, w, x}))

@[simp]
theorem id_def (D : DblCatLax.{u, v, w, x}) :
    (𝟙 D : D ⟶ D) = LaxDoubleFunctor.id D := (rfl)

@[simp]
theorem comp_def {D E K : DblCatLax.{u, v, w, x}} (F : D ⟶ E) (G : E ⟶ K) :
    F ≫ G = F.comp G := (rfl)

@[simp]
theorem whiskerLeft_def {D E K : DblCatLax.{u, v, w, x}} (F : D ⟶ E)
    {G H : E ⟶ K} (τ : G ⟶ H) :
    Bicategory.whiskerLeft F τ = LaxTightTrans.whiskerLeft F τ := by
  -- `Bicategory.whiskerLeft` on `CatEnriched DblCatLax` unfolds via `CatEnriched.hComp` and
  -- `enrichedCategory.comp` to `LaxTightTrans.hcomp (𝟙 F) τ`.
  change LaxTightTrans.hcomp (𝟙 F) τ = LaxTightTrans.whiskerLeft F τ
  exact LaxTightTrans.id_hcomp F τ

@[simp]
theorem whiskerRight_def {D E K : DblCatLax.{u, v, w, x}} {F G : D ⟶ E}
    (τ : F ⟶ G) (H : E ⟶ K) :
    Bicategory.whiskerRight τ H = LaxTightTrans.whiskerRight τ H := by
  -- `Bicategory.whiskerRight` on `CatEnriched DblCatLax` unfolds via `CatEnriched.hComp` and
  -- `enrichedCategory.comp` to `LaxTightTrans.hcomp τ (𝟙 H)`.
  change LaxTightTrans.hcomp τ (𝟙 H) = LaxTightTrans.whiskerRight τ H
  exact LaxTightTrans.hcomp_id H τ

end DblCatLax

namespace DblCat

/-- The strict 2-functor viewing pseudo double functors as lax double functors. -/
-- Exposed so the endpoint objects and double functors of mapped tight transformations compute.
@[expose]
def toLax : StrictPseudofunctor DblCat.{u, v, w, x} DblCatLax.{u, v, w, x} :=
  StrictPseudofunctor.mk''
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun D ↦ ⟨D⟩)
        (fun D E ↦ PseudoDoubleFunctor.toLaxFunctor D E)
      map_id D := PseudoDoubleFunctor.id_toLax
      map_comp F G := PseudoDoubleFunctor.comp_toLax F G
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        rw [DblCatLax.whiskerLeft_def]
        exact PseudoDoubleFunctor.whiskerLeft_eq_lax F τ
      map₂_whisker_right τ H := by
        rw [DblCatLax.whiskerRight_def]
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
instance (D E : DblCat.{u, v, w, x}) : (toLax.mapFunctor D E).Full := by
  rw [toLax_mapFunctor]
  exact (PseudoDoubleFunctor.fullyFaithfulToLaxFunctor D E).full

/-- Forgetting to lax double functors is locally faithful. -/
instance (D E : DblCat.{u, v, w, x}) : (toLax.mapFunctor D E).Faithful := by
  rw [toLax_mapFunctor]
  exact (PseudoDoubleFunctor.fullyFaithfulToLaxFunctor D E).faithful

end DblCat

end TauCeti
