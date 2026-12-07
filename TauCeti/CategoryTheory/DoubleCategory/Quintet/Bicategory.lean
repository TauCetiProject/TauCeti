/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Quintet.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Bicategory

/-!
# Horizontal evaluation of quintets

Removing the identity vertical sides of a quintet square defines a strict
2-functor from the horizontal globular bicategory to the original strict
bicategory. In particular it preserves whiskering and coherence, allowing
quintets with path boundaries to be evaluated before evaluating the paths.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
-/

public section

universe w v u

namespace TauCeti.StrictDoubleCategory.quintet

open CategoryTheory
open scoped Bicategory

variable (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Removing identity vertical sides preserves the complete strict 2-category structure.
The object and arrow maps compute in dependent cell types. -/
@[expose]
def horizontalBicategoryEvaluation : StrictPseudofunctor (quintet B).HorizontalBicategory B :=
  StrictPseudofunctor.mk'' {
    obj a := a.obj
    map f := f.edge
    map₂ α := (horizontalEvaluation _ _).map α
    map₂_id f := (horizontalEvaluation _ _).map_id f
    map₂_comp α β := (horizontalEvaluation _ _).map_comp α β
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left f g g' α := by
      -- Normalize the hom-category wrappers before rewriting the boundary-indexed square.
      change horizontalCellEquiv (f ≫ g) (f ≫ g') (f ◁ α) =
        𝟙 _ ≫ f.edge ◁ horizontalCellEquiv g g' α ≫ 𝟙 _
      rw [horizontalCellEquiv_apply, horizontalCellEquiv_apply,
        HorizontalBicategory.whiskerLeft_cell]
      erw [cellEquiv_hComp, cellEquiv_vId]
      simp only [Category.id_comp, Category.comp_id]
      bicategory
    map₂_whisker_right α g := by
      -- Normalize the hom-category wrappers before rewriting the boundary-indexed square.
      change horizontalCellEquiv (_ ≫ g) (_ ≫ g) (α ▷ g) =
        𝟙 _ ≫ (horizontalCellEquiv _ _ α) ▷ g.edge ≫ 𝟙 _
      rw [horizontalCellEquiv_apply, horizontalCellEquiv_apply,
        HorizontalBicategory.whiskerRight_cell]
      erw [cellEquiv_hComp, cellEquiv_vId]
      simp only [Category.id_comp, Category.comp_id]
      bicategory }

@[simp]
theorem horizontalBicategoryEvaluation_obj (a : (quintet B).HorizontalBicategory) :
    (horizontalBicategoryEvaluation B).obj a = a.obj := (rfl)

@[simp]
theorem horizontalBicategoryEvaluation_map {a b : (quintet B).HorizontalBicategory}
    (f : a ⟶ b) : (horizontalBicategoryEvaluation B).map f = f.edge := (rfl)

/-- Evaluation of 2-cells is the existing removal of the vertical identity boundaries. -/
@[simp]
theorem horizontalBicategoryEvaluation_map₂ {a b : (quintet B).HorizontalBicategory}
    {f g : a ⟶ b} (α : f ⟶ g) :
    (horizontalBicategoryEvaluation B).map₂ α = horizontalCellEquiv f g α := (rfl)

end TauCeti.StrictDoubleCategory.quintet
