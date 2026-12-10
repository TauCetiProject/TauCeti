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

section

universe u' v'

private def toPrelax {D E : DblCat.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    F.toPrelaxDoubleFunctor ⟶ G.toPrelaxDoubleFunctor :=
  eqToHom (PseudoDoubleFunctor.toLax_toPrelaxDoubleFunctor F).symm ≫
    τ.toPrelaxTightTrans ≫
    eqToHom (PseudoDoubleFunctor.toLax_toPrelaxDoubleFunctor G)

private theorem toPrelax_heq {D E : DblCat.{u, v, w, x}} {F G : D ⟶ E} (τ : F ⟶ G) :
    toPrelax τ ≍ τ.toPrelaxTightTrans :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private theorem prelax_congr_toPrelax_heq
    {D E : DblCat.{u, v, w, x}} {β : PrelaxDoubleFunctor D E → PrelaxDoubleFunctor D E → Type*}
    (f : ∀ {F' G' : PrelaxDoubleFunctor D E}, (F' ⟶ G') → β F' G')
    {F G : D ⟶ E} (τ : F ⟶ G) :
    f τ.toPrelaxTightTrans ≍ f (toPrelax τ) := by
  have h : ∀ {F₁ F₂ G₁ G₂ : PrelaxDoubleFunctor D E}, F₁ = F₂ → G₁ = G₂ →
      ∀ {α₁ : F₁ ⟶ G₁} {α₂ : F₂ ⟶ G₂}, α₁ ≍ α₂ → f α₁ ≍ f α₂ := by
    rintro _ _ _ _ rfl rfl α _ h
    cases eq_of_heq h
    rfl
  exact h (PseudoDoubleFunctor.toLax_toPrelaxDoubleFunctor F)
    (PseudoDoubleFunctor.toLax_toPrelaxDoubleFunctor G) (toPrelax_heq τ).symm

private theorem toCatHom₂_eq_toPrelax
    {D E : DblCat.{u, v, w, x}}
    {C₁ C₂ : Type u'} [Category.{v'} C₁] [Category.{v'} C₂]
    {mapF : PrelaxDoubleFunctor D E → (C₁ ⥤ C₂)}
    (mapT : ∀ {F' G' : PrelaxDoubleFunctor D E}, (F' ⟶ G') → (mapF F' ⟶ mapF G'))
    {F G : D ⟶ E} (τ : F ⟶ G) :
    (mapT τ.toPrelaxTightTrans).toCatHom₂ = (mapT (toPrelax τ)).toCatHom₂ :=
  eq_of_heq (prelax_congr_toPrelax_heq (fun α ↦ (mapT α).toCatHom₂) τ)

private theorem toPrelax_id {D E : DblCat.{u, v, w, x}} (F : D ⟶ E) :
    toPrelax (𝟙 F) = 𝟙 F.toPrelaxDoubleFunctor :=
  eq_of_heq <| (toPrelax_heq (𝟙 F)).trans
    (heq_of_eq (PseudoDoubleFunctor.id_toPrelaxTightTrans F))

private theorem toPrelax_comp {D E : DblCat.{u, v, w, x}} {F G H : D ⟶ E}
    (τ : F ⟶ G) (σ : G ⟶ H) :
    toPrelax (τ ≫ σ) = toPrelax τ ≫ toPrelax σ := by
  dsimp only [toPrelax]
  rw [PseudoDoubleFunctor.comp_toPrelaxTightTrans]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem toPrelax_whiskerLeft {D E K : DblCat.{u, v, w, x}}
    (F : D ⟶ E) {G H : E ⟶ K} (τ : G ⟶ H) :
    toPrelax (Bicategory.whiskerLeft F τ) =
      PrelaxTightTrans.whiskerLeft F.toPrelaxDoubleFunctor (toPrelax τ) :=
  eq_of_heq <| (toPrelax_heq _).trans <|
    (heq_of_eq <| by
      rw [whiskerLeft_def]
      exact PseudoDoubleFunctor.whiskerLeft_toPrelaxTightTrans F τ).trans <|
    prelax_congr_toPrelax_heq (PrelaxTightTrans.whiskerLeft F.toPrelaxDoubleFunctor) τ

private theorem toPrelax_whiskerRight {D E K : DblCat.{u, v, w, x}}
    {F G : D ⟶ E} (τ : F ⟶ G) (H : E ⟶ K) :
    toPrelax (Bicategory.whiskerRight τ H) =
      PrelaxTightTrans.whiskerRight (toPrelax τ) H.toPrelaxDoubleFunctor :=
  eq_of_heq <| (toPrelax_heq _).trans <|
    (heq_of_eq <| by
      rw [whiskerRight_def]
      exact PseudoDoubleFunctor.whiskerRight_toPrelaxTightTrans τ H).trans <|
    prelax_congr_toPrelax_heq (fun α ↦ PrelaxTightTrans.whiskerRight α H.toPrelaxDoubleFunctor) τ

end

/-- The strict 2-functor taking the tight category of a pseudo double category. -/
-- Exposed so the endpoint categories and functors of its 2-cells compute.
@[expose] def tight : StrictPseudofunctor DblCat.{u, v, w, x} Cat.{v, u} :=
  StrictPseudofunctor.mk''
    { obj D := Cat.of D
      map F := F.toFunctor.toCatHom
      map₂ τ := τ.toPrelaxTightTrans.toNatTrans.toCatHom₂
      map₂_id F := by
        rw [toCatHom₂_eq_toPrelax PrelaxTightTrans.toNatTrans (𝟙 F),
          toPrelax_id, PrelaxTightTrans.id_toNatTrans, NatTrans.toCatHom₂_id]
      map₂_comp τ σ := by
        rw [toCatHom₂_eq_toPrelax PrelaxTightTrans.toNatTrans (τ ≫ σ),
          toCatHom₂_eq_toPrelax PrelaxTightTrans.toNatTrans τ,
          toCatHom₂_eq_toPrelax PrelaxTightTrans.toNatTrans σ,
          toPrelax_comp, PrelaxTightTrans.comp_toNatTrans, NatTrans.toCatHom₂_comp]
      map_id D := by
        apply Cat.ext
        exact PrelaxDoubleFunctor.id_toFunctor
      map_comp F G := by
        apply Cat.ext
        exact PrelaxDoubleFunctor.comp_toFunctor F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        rw [toCatHom₂_eq_toPrelax PrelaxTightTrans.toNatTrans (Bicategory.whiskerLeft F τ),
          toCatHom₂_eq_toPrelax PrelaxTightTrans.toNatTrans τ,
          conj_eqToHom_iff_heq', toPrelax_whiskerLeft, PrelaxTightTrans.whiskerLeft_toNatTrans]
        exact heq_of_eq (NatTrans.toCatHom₂_whiskerLeft _ _)
      map₂_whisker_right τ H := by
        rw [toCatHom₂_eq_toPrelax PrelaxTightTrans.toNatTrans (Bicategory.whiskerRight τ H),
          toCatHom₂_eq_toPrelax PrelaxTightTrans.toNatTrans τ,
          conj_eqToHom_iff_heq', toPrelax_whiskerRight, PrelaxTightTrans.whiskerRight_toNatTrans]
        exact heq_of_eq (NatTrans.toCatHom₂_whiskerRight _ _) }

/-- The strict 2-functor taking the category of loose arrows of a pseudo double category. -/
-- Exposed so the endpoint categories and functors of its 2-cells compute.
@[expose] def looseArrow : StrictPseudofunctor DblCat.{u, v, w, x}
    Cat.{max v x, max u w} :=
  StrictPseudofunctor.mk''
    { obj D := Cat.of (LooseArrow D)
      map F := F.toPrelaxDoubleFunctor.mapLooseArrow.toCatHom
      map₂ τ := τ.toPrelaxTightTrans.toLooseArrowNatTrans.toCatHom₂
      map₂_id F := by
        rw [toCatHom₂_eq_toPrelax PrelaxTightTrans.toLooseArrowNatTrans (𝟙 F),
          toPrelax_id, PrelaxTightTrans.toLooseArrowNatTrans_id, NatTrans.toCatHom₂_id]
      map₂_comp τ σ := by
        rw [toCatHom₂_eq_toPrelax PrelaxTightTrans.toLooseArrowNatTrans (τ ≫ σ),
          toCatHom₂_eq_toPrelax PrelaxTightTrans.toLooseArrowNatTrans τ,
          toCatHom₂_eq_toPrelax PrelaxTightTrans.toLooseArrowNatTrans σ,
          toPrelax_comp, PrelaxTightTrans.toLooseArrowNatTrans_comp, NatTrans.toCatHom₂_comp]
      map_id D := by
        apply Cat.ext
        exact PrelaxDoubleFunctor.id_mapLooseArrow
      map_comp F G := by
        apply Cat.ext
        exact PrelaxDoubleFunctor.comp_mapLooseArrow F.toPrelaxDoubleFunctor
          G.toPrelaxDoubleFunctor
      map₂_whisker_left {_ _ _} F {_ _} τ := by
        rw [toCatHom₂_eq_toPrelax PrelaxTightTrans.toLooseArrowNatTrans
            (Bicategory.whiskerLeft F τ),
          toCatHom₂_eq_toPrelax PrelaxTightTrans.toLooseArrowNatTrans τ,
          conj_eqToHom_iff_heq', toPrelax_whiskerLeft]
        exact heq_of_eq <| (congrArg NatTrans.toCatHom₂
          (PrelaxTightTrans.toLooseArrowNatTrans_whiskerLeft _ _)).trans
          (NatTrans.toCatHom₂_whiskerLeft _ _)
      map₂_whisker_right τ H := by
        rw [toCatHom₂_eq_toPrelax PrelaxTightTrans.toLooseArrowNatTrans
            (Bicategory.whiskerRight τ H),
          toCatHom₂_eq_toPrelax PrelaxTightTrans.toLooseArrowNatTrans τ,
          conj_eqToHom_iff_heq', toPrelax_whiskerRight]
        exact heq_of_eq <| (congrArg NatTrans.toCatHom₂
          (PrelaxTightTrans.toLooseArrowNatTrans_whiskerRight _ _)).trans
          (NatTrans.toCatHom₂_whiskerRight _ _) }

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

/-- Transport the loose-arrow image of a tight transformation to explicitly equal source
and target functors. The heterogeneous equality permits either boundary to be rebundled. -/
theorem looseArrow_map₂_eqToHom {D E : DblCat.{u, v, w, x}} {F G : D ⟶ E}
    (τ : F ⟶ G) {F' G' : looseArrow.obj D ⟶ looseArrow.obj E}
    (hF : looseArrow.map F = F') (hG : looseArrow.map G = G')
    {θ : F'.toFunctor ⟶ G'.toFunctor}
    (h : τ.toPrelaxTightTrans.toLooseArrowNatTrans ≍ θ) :
    looseArrow.map₂ τ = eqToHom hF ≫ θ.toCatHom₂ ≫ eqToHom hG.symm := by
  rw [conj_eqToHom_iff_heq' _ _ hF hG.symm]
  cases hF
  cases hG
  exact heq_of_eq (congrArg NatTrans.toCatHom₂ (eq_of_heq h))

/-- A tight transformation is determined by its natural transformation on loose arrows:
the component on a loose identity also recovers its tight component. -/
instance looseArrow_mapFunctor_faithful (D E : DblCat.{u, v, w, x}) :
    (looseArrow.mapFunctor D E).Faithful where
  map_injective {F G} τ σ h := by
    apply LaxTightTrans.ext_toPrelax
    apply (PrelaxTightTrans.mapLooseArrowFunctor D E).map_injective
    exact congrArg Cat.Hom₂.toNatTrans h

end TauCeti.DblCat
