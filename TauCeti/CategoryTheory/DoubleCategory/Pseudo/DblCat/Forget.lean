/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import TauCeti.CategoryTheory.Category.Cat

/-!
# The tight and loose-arrow 2-functors

The strict 2-functors `DblCat.tight` and `DblCat.looseArrow` send a pseudo double category
to its tight category and its category of loose arrows, respectively. They send tight
transformations to the natural transformations already constructed on these categories.
These projections allow adjunctions and equivalences of double categories to be studied
in the ordinary categories of objects and of loose arrows.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, §6.
-/

public section

universe u v w x

namespace TauCeti.DblCat

open CategoryTheory

/-- The strict 2-functor taking the tight category of a pseudo double category. -/
-- Exposed so the endpoint categories and functors of its 2-cells compute.
@[expose] def tight : StrictPseudofunctor DblCat.{u, v, w, x} Cat.{v, u} :=
  StrictPseudofunctor.mk''
    { obj D := Cat.of D
      map F := F.toFunctor.toCatHom
      map₂ τ := τ.toPrelaxTightTrans.toNatTrans.toCatHom₂
      map₂_id F := by
        dsimp only [PseudoDoubleFunctor.toLax]
        rw [PseudoDoubleFunctor.id_toPrelaxTightTrans, PrelaxTightTrans.id_toNatTrans,
          NatTrans.toCatHom₂_id]
      map₂_comp τ σ := by
        rw [PseudoDoubleFunctor.comp_toPrelaxTightTrans, PrelaxTightTrans.comp_toNatTrans,
          NatTrans.toCatHom₂_comp]
        rfl
      map_id D := by
        apply Cat.ext
        exact PrelaxDoubleFunctor.id_toFunctor
      map_comp F G := by
        apply Cat.ext
        exact PrelaxDoubleFunctor.comp_toFunctor F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        simp only [whiskerLeft_def, PseudoDoubleFunctor.whiskerLeft_toPrelaxTightTrans,
          PrelaxTightTrans.whiskerLeft_toNatTrans]
        exact (NatTrans.toCatHom₂_whiskerLeft F.toFunctor τ.toPrelaxTightTrans.toNatTrans).trans
          (eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)
      map₂_whisker_right τ H := by
        simp only [whiskerRight_def, PseudoDoubleFunctor.whiskerRight_toPrelaxTightTrans,
          PrelaxTightTrans.whiskerRight_toNatTrans]
        exact (NatTrans.toCatHom₂_whiskerRight τ.toPrelaxTightTrans.toNatTrans H.toFunctor).trans
          (eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm) }

/-- The strict 2-functor taking the category of loose arrows of a pseudo double category. -/
-- Exposed so the endpoint categories and functors of its 2-cells compute.
@[expose] def looseArrow : StrictPseudofunctor DblCat.{u, v, w, x}
    Cat.{max v x, max u w} :=
  StrictPseudofunctor.mk''
    { obj D := Cat.of (LooseArrow D)
      map F := F.toPrelaxDoubleFunctor.mapLooseArrow.toCatHom
      map₂ τ := τ.toPrelaxTightTrans.toLooseArrowNatTrans.toCatHom₂
      map₂_id F := by
        dsimp only [PseudoDoubleFunctor.toLax]
        rw [PseudoDoubleFunctor.id_toPrelaxTightTrans,
          PrelaxTightTrans.toLooseArrowNatTrans_id, NatTrans.toCatHom₂_id]
      map₂_comp τ σ := by
        rw [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
          PrelaxTightTrans.toLooseArrowNatTrans_comp, NatTrans.toCatHom₂_comp]
        rfl
      map_id D := by
        apply Cat.ext
        exact PrelaxDoubleFunctor.id_mapLooseArrow
      map_comp F G := by
        apply Cat.ext
        exact PrelaxDoubleFunctor.comp_mapLooseArrow F.toPrelaxDoubleFunctor
          G.toPrelaxDoubleFunctor
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        simp only [whiskerLeft_def, PseudoDoubleFunctor.whiskerLeft_toPrelaxTightTrans]
        exact (congrArg NatTrans.toCatHom₂
          (PrelaxTightTrans.toLooseArrowNatTrans_whiskerLeft _ _)).trans <|
          (NatTrans.toCatHom₂_whiskerLeft F.toPrelaxDoubleFunctor.mapLooseArrow
            τ.toPrelaxTightTrans.toLooseArrowNatTrans).trans
            (eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)
      map₂_whisker_right τ H := by
        simp only [whiskerRight_def, PseudoDoubleFunctor.whiskerRight_toPrelaxTightTrans]
        exact (congrArg NatTrans.toCatHom₂
          (PrelaxTightTrans.toLooseArrowNatTrans_whiskerRight _ _)).trans <|
          (NatTrans.toCatHom₂_whiskerRight τ.toPrelaxTightTrans.toLooseArrowNatTrans
            H.toPrelaxDoubleFunctor.mapLooseArrow).trans
            (eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm) }

@[simp]
theorem tight_obj (D : DblCat.{u, v, w, x}) : tight.obj D = Cat.of D := (rfl)

@[simp]
theorem tight_map_toFunctor {D E : DblCat.{u, v, w, x}} (F : D ⟶ E) :
    (tight.map F).toFunctor = F.toFunctor := (rfl)

@[simp]
theorem tight_map₂_toNatTrans {D E : DblCat.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    (tight.map₂ τ).toNatTrans = τ.toPrelaxTightTrans.toNatTrans := (rfl)

@[simp]
theorem looseArrow_obj (D : DblCat.{u, v, w, x}) :
    looseArrow.obj D = Cat.of (LooseArrow D) := (rfl)

@[simp]
theorem looseArrow_map_toFunctor {D E : DblCat.{u, v, w, x}} (F : D ⟶ E) :
    (looseArrow.map F).toFunctor = F.toPrelaxDoubleFunctor.mapLooseArrow := (rfl)

@[simp]
theorem looseArrow_map₂_toNatTrans {D E : DblCat.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    (looseArrow.map₂ τ).toNatTrans = τ.toPrelaxTightTrans.toLooseArrowNatTrans := (rfl)

end TauCeti.DblCat
