/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import Mathlib.CategoryTheory.Bicategory.CatEnriched

/-!
# The strict 2-category of oplax double functors

`DblCatOplax` has pseudo double categories as objects, oplax double functors as
1-morphisms, and tight transformations as 2-morphisms. Its strict bicategory structure
makes bicategorical adjunctions and equivalences available for oplax double functors.
The strict 2-functor `DblCat.toOplax` retains objects and tight transformations while
forgetting invertibility of the comparison cells of pseudo double functors. This embedding
is fully faithful on each hom-category.

Mathlib's `CatEnriched` construction supplies `Bicategory` and `Bicategory.Strict` from the
oplax hom-categories and horizontal composition, matching `DblCat`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Proposition 6.8 and the following paragraph
  ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Proposition 6.17).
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

/-- Oplax hom-categories, enriched over `Cat` by horizontal composition of tight
transformations. -/
instance enrichedCategory :
    EnrichedCategory Cat.{max u v w x, max u v w x} DblCatOplax.{u, v, w, x} where
  Hom D E := Cat.of (OplaxDoubleFunctor D E)
  id D := (Cat.fromChosenTerminalEquiv.symm (OplaxDoubleFunctor.id D)).toCatHom
  comp _ _ _ :=
    ({ obj p := p.1.comp p.2
       map f := OplaxTightTrans.hcomp f.1 f.2
       map_id p := by simp [OplaxTightTrans.hcomp_def]
       map_comp f g := OplaxTightTrans.hcomp_comp f.1 g.1 f.2 g.2 } :
      OplaxDoubleFunctor _ _ × OplaxDoubleFunctor _ _ ⥤ OplaxDoubleFunctor _ _).toCatHom
  id_comp D E := Cat.Hom.ext <| CategoryTheory.Functor.ext
    (fun (F : OplaxDoubleFunctor D E) ↦ OplaxDoubleFunctor.id_comp F)
    fun (F G : OplaxDoubleFunctor D E) τ ↦ by
      -- Compute Cat's terminal-category insertion and hom-category composition on 2-cells.
      change OplaxTightTrans.hcomp (𝟙 (OplaxDoubleFunctor.id D)) τ =
        eqToHom (OplaxDoubleFunctor.id_comp F) ≫ τ ≫ eqToHom (OplaxDoubleFunctor.id_comp G).symm
      rw [OplaxTightTrans.id_hcomp, ← Category.assoc]
      exact (Iso.eq_comp_inv (eqToIso (OplaxDoubleFunctor.id_comp G))).2
        (OplaxTightTrans.whiskerLeft_id_comp τ)
  comp_id D E := Cat.Hom.ext <| CategoryTheory.Functor.ext
    (fun (F : OplaxDoubleFunctor D E) ↦ OplaxDoubleFunctor.comp_id F)
    fun (F G : OplaxDoubleFunctor D E) τ ↦ by
      -- Compute Cat's terminal-category insertion and hom-category composition on 2-cells.
      change OplaxTightTrans.hcomp τ (𝟙 (OplaxDoubleFunctor.id E)) =
        eqToHom (OplaxDoubleFunctor.comp_id F) ≫ τ ≫ eqToHom (OplaxDoubleFunctor.comp_id G).symm
      rw [OplaxTightTrans.hcomp_id, ← Category.assoc]
      exact (Iso.eq_comp_inv (eqToIso (OplaxDoubleFunctor.comp_id G))).2
        (OplaxTightTrans.whiskerRight_comp_id τ)
  assoc D E K L := Cat.Hom.ext <| CategoryTheory.Functor.ext
    (fun (p : OplaxDoubleFunctor D E × (OplaxDoubleFunctor E K × OplaxDoubleFunctor K L)) ↦
      OplaxDoubleFunctor.comp_assoc p.1 p.2.1 p.2.2)
    fun (p q : OplaxDoubleFunctor D E × (OplaxDoubleFunctor E K × OplaxDoubleFunctor K L)) f ↦ by
      -- Compute Cat's product associator and horizontal composition functors on 2-cells.
      change OplaxTightTrans.hcomp (OplaxTightTrans.hcomp f.1 f.2.1) f.2.2 =
        eqToHom (OplaxDoubleFunctor.comp_assoc p.1 p.2.1 p.2.2) ≫
          OplaxTightTrans.hcomp f.1 (OplaxTightTrans.hcomp f.2.1 f.2.2) ≫
          eqToHom (OplaxDoubleFunctor.comp_assoc q.1 q.2.1 q.2.2).symm
      rw [← Category.assoc]
      exact (Iso.eq_comp_inv (eqToIso (OplaxDoubleFunctor.comp_assoc q.1 q.2.1 q.2.2))).2
        (OplaxTightTrans.hcomp_assoc f.1 f.2.1 f.2.2)

/-- The bicategory of pseudo double categories, oplax double functors, and tight transformations. -/
instance bicategory : Bicategory DblCatOplax.{u, v, w, x} :=
  -- Keep functor and hom-category projections computable.
  { (inferInstanceAs (Bicategory (CatEnriched DblCatOplax.{u, v, w, x})) :
      Bicategory DblCatOplax.{u, v, w, x}) with
    toCategoryStruct := categoryStruct
    homCategory := homCategory }

/-- Double functor composition is strictly associative and unital. -/
instance strict : Bicategory.Strict DblCatOplax.{u, v, w, x} :=
  inferInstanceAs (Bicategory.Strict (CatEnriched DblCatOplax.{u, v, w, x}))

@[simp]
theorem id_def (D : DblCatOplax.{u, v, w, x}) :
    (𝟙 D : D ⟶ D) = OplaxDoubleFunctor.id D := (rfl)

@[simp]
theorem comp_def {D E K : DblCatOplax.{u, v, w, x}} (F : D ⟶ E) (G : E ⟶ K) :
    F ≫ G = F.comp G := (rfl)

@[simp]
theorem whiskerLeft_def {D E K : DblCatOplax.{u, v, w, x}} (F : D ⟶ E)
    {G H : E ⟶ K} (τ : G ⟶ H) :
    Bicategory.whiskerLeft F τ = OplaxTightTrans.whiskerLeft F τ := by
  -- `Bicategory.whiskerLeft` on `CatEnriched DblCatOplax` unfolds via `CatEnriched.hComp` and
  -- `enrichedCategory.comp` to `OplaxTightTrans.hcomp (𝟙 F) τ`.
  change OplaxTightTrans.hcomp (𝟙 F) τ = OplaxTightTrans.whiskerLeft F τ
  exact OplaxTightTrans.id_hcomp F τ

@[simp]
theorem whiskerRight_def {D E K : DblCatOplax.{u, v, w, x}} {F G : D ⟶ E}
    (τ : F ⟶ G) (H : E ⟶ K) :
    Bicategory.whiskerRight τ H = OplaxTightTrans.whiskerRight τ H := by
  -- `Bicategory.whiskerRight` on `CatEnriched DblCatOplax` unfolds via `CatEnriched.hComp` and
  -- `enrichedCategory.comp` to `OplaxTightTrans.hcomp τ (𝟙 H)`.
  change OplaxTightTrans.hcomp τ (𝟙 H) = OplaxTightTrans.whiskerRight τ H
  exact OplaxTightTrans.hcomp_id H τ

end DblCatOplax

namespace DblCat

/-- The strict 2-functor viewing pseudo double functors as oplax double functors. -/
-- Exposed so the endpoint objects and double functors of mapped tight transformations compute.
@[expose]
def toOplax : StrictPseudofunctor DblCat.{u, v, w, x} DblCatOplax.{u, v, w, x} :=
  StrictPseudofunctor.mk''
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun D ↦ ⟨D⟩)
        (fun D E ↦ PseudoDoubleFunctor.toOplaxFunctor D E)
      map_id D := PseudoDoubleFunctor.id_toOplax
      map_comp F G := PseudoDoubleFunctor.comp_toOplax F G
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        rw [DblCatOplax.whiskerLeft_def]
        exact PseudoDoubleFunctor.tightTransToOplax_whiskerLeft F τ
      map₂_whisker_right τ H := by
        rw [DblCatOplax.whiskerRight_def]
        exact PseudoDoubleFunctor.tightTransToOplax_whiskerRight τ H }

@[simp]
theorem toOplax_obj (D : DblCat.{u, v, w, x}) : toOplax.obj D = ⟨D⟩ := (rfl)

@[simp]
theorem toOplax_map {D E : DblCat.{u, v, w, x}} (F : D ⟶ E) :
    toOplax.map F = F.toOplax := (rfl)

@[simp]
theorem toOplax_map₂ {D E : DblCat.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    toOplax.map₂ τ = PseudoDoubleFunctor.tightTransToOplax τ := (rfl)

@[simp]
theorem toOplax_mapFunctor (D E : DblCat.{u, v, w, x}) :
    toOplax.mapFunctor D E = PseudoDoubleFunctor.toOplaxFunctor D E := (rfl)

/-- Forgetting to oplax double functors is locally full. -/
instance (D E : DblCat.{u, v, w, x}) : (toOplax.mapFunctor D E).Full := by
  rw [toOplax_mapFunctor]
  exact (PseudoDoubleFunctor.fullyFaithfulToOplaxFunctor D E).full

/-- Forgetting to oplax double functors is locally faithful. -/
instance (D E : DblCat.{u, v, w, x}) : (toOplax.mapFunctor D E).Faithful := by
  rw [toOplax_mapFunctor]
  exact (PseudoDoubleFunctor.fullyFaithfulToOplaxFunctor D E).faithful

end DblCat

end TauCeti
