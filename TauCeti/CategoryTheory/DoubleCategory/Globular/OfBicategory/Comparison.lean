/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.OfBicategory.Functor
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Recovering a strict 2-category from its globular double presentation

Evaluation of the horizontal globular bicategory of a strict bicategory's double
presentation has a strict inverse. The inverse inserts the object, arrow and cell
wrappers; both composites are equal to identity strict 2-functors. Thus the double
presentation retains the full strict 2-category, including its specified 2-cells.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 2.1 and 3.1.
* T. M. Fiore, S. Paoli, and D. A. Pronk, *Model structures on the category of small double
  categories*, Algebraic & Geometric Topology **8** (2008), 1855–1959; Proposition 2.5.
-/

public section

universe s w v u h w' v' u'

namespace TauCeti.StrictDoubleCategory.GlobularDouble

open CategoryTheory
open scoped Bicategory

variable (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Insert a strict bicategory into the horizontal globular bicategory of its double
presentation. The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def inclusion : StrictPseudofunctor B (doubleCategory B).HorizontalBicategory :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨a⟩
    map f := ⟨f⟩
    map₂ α := ⟨(cellEquiv B _ _).symm α⟩
    map₂_id f := by
      apply HorizontalGlobular.hom_ext
      apply (cellEquiv B _ _).injective
      erw [HorizontalGlobular.id_cell, cellEquiv_vId]
      exact (cellEquiv B f f).apply_symm_apply _
    map₂_comp {a b} {_ _ _} α β := by
      apply HorizontalGlobular.hom_ext
      apply (cellEquiv B _ _).injective
      -- Match the hom-category operations through the horizontal bicategory instance.
      erw [HorizontalGlobular.comp_cell, DoubleCategoryStruct.Cell.cast_rfl,
        cellEquiv_vComp]
      simp only [Equiv.apply_symm_apply]
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left f _ _ α := by
      apply HorizontalGlobular.hom_ext
      apply (cellEquiv B _ _).injective
      rw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
      simp only [DoubleCategoryStruct.Cell.cast_rfl,
        HorizontalBicategory.whiskerLeft_cell, cellEquiv_hComp, cellEquiv_vId,
        Equiv.apply_symm_apply, CategoryTheory.Bicategory.id_whiskerRight,
        Category.id_comp]
    map₂_whisker_right α g := by
      apply HorizontalGlobular.hom_ext
      apply (cellEquiv B _ _).injective
      rw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
      simp only [DoubleCategoryStruct.Cell.cast_rfl,
        HorizontalBicategory.whiskerRight_cell, cellEquiv_hComp, cellEquiv_vId,
        Equiv.apply_symm_apply, CategoryTheory.Bicategory.whiskerLeft_id,
        Category.comp_id] }

@[simp]
theorem inclusion_obj (a : B) : ((inclusion B).obj a).obj = a := (rfl)

@[simp]
theorem inclusion_map {a b : B} (f : a ⟶ b) : ((inclusion B).map f).edge = f := (rfl)

/-- Inclusion retains the original 2-cell under the cell equivalence. -/
@[simp]
theorem inclusion_map₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    cellEquiv B f g ((inclusion B).map₂ α).cell = α :=
  (cellEquiv B f g).apply_symm_apply α

/-- Evaluation after inclusion is the identity on the full strict 2-functor data. -/
@[simp]
theorem inclusion_comp_evaluation :
    (inclusion B).comp (evaluation B) = StrictPseudofunctor.id B := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq ((cellEquiv B f g).apply_symm_apply α)

/-- Inclusion after evaluation recovers the full horizontal globular strict 2-category. -/
@[simp]
theorem evaluation_comp_inclusion :
    (evaluation B).comp (inclusion B) =
      StrictPseudofunctor.id (doubleCategory B).HorizontalBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    apply heq_of_eq
    apply HorizontalGlobular.hom_ext
    exact (cellEquiv B f.edge g.edge).symm_apply_apply α.cell

end TauCeti.StrictDoubleCategory.GlobularDouble

namespace CategoryTheory.StrictPseudofunctor

open TauCeti TauCeti.StrictDoubleCategory TauCeti.StrictDoubleCategory.GlobularDouble
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  {C : Type u'} [Bicategory.{w', v'} C] [Bicategory.Strict C]

/-- Evaluation is natural in strict 2-functors, as an equality of strict 2-functors. -/
theorem globularDoubleFunctor_evaluation_naturality (F : StrictPseudofunctor B C) :
    F.globularDoubleFunctor.mapHorizontalBicategory.comp (GlobularDouble.evaluation C) =
      (GlobularDouble.evaluation B).comp F := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    apply heq_of_eq
    -- Expand only the mapped globular cell, using the public computation lemmas.
    erw [evaluation_map₂, StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell,
      DoubleCategoryStruct.Cell.cast_rfl]
    exact F.globularDoubleFunctor_map α.cell

/-- Inclusion is natural in strict 2-functors. Together with evaluation naturality and
the strict inverse laws, this identifies both presentations functorially. -/
theorem globularDoubleFunctor_inclusion_naturality (F : StrictPseudofunctor B C) :
    (inclusion B).comp F.globularDoubleFunctor.mapHorizontalBicategory =
      F.comp (inclusion C) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    apply heq_of_eq
    apply HorizontalGlobular.hom_ext
    apply (cellEquiv C _ _).injective
    erw [StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell,
      DoubleCategoryStruct.Cell.cast_rfl, StrictPseudofunctor.globularDoubleFunctor_map,
      inclusion_map₂, inclusion_map₂]
    rfl

end CategoryTheory.StrictPseudofunctor

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct
open scoped Bicategory

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

/-- Evaluating the horizontal bicategory after `ofGlobularDouble` recovers
`GlobularDouble.evaluation` on `D.HorizontalBicategory`. -/
@[simp]
theorem ofGlobularDouble_mapHorizontalBicategory :
    D.ofGlobularDouble.mapHorizontalBicategory =
      GlobularDouble.evaluation D.HorizontalBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q α
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    apply heq_of_eq
    apply HorizontalGlobular.hom_ext
    rw [StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell, ofGlobularDouble_map,
      GlobularDouble.evaluation_map₂]
    exact eq_of_heq (Cell.cast_heq _ _ _ _ _)

end TauCeti.StrictDoubleCategory
