/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Horizontal composition of negative walking-adjunction cells

The negative ordinal interpretation sends horizontal pasting to ordinal sum in
reversed factor order in the opposite augmented simplex category. Left
whiskering acts on the first ordinal block; right whiskering acts on the second.
The formulas include empty paths and arbitrary cells, with explicit boundary
transports. They identify the full two-variable composition functor.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse cell reversal and the positive ordinal comparisons, together with Mathlib's
opposite monoidal structure and Robin Carlier's ordinal-sum tensor product.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Opposite Simplicial

/-- Left whiskering a negative cell acts on the first ordinal block and fixes
its second block, in the opposite augmented simplex category. -/
theorem minusOrdinal_map_whiskerLeft (r : minus ⟶ minus) {p q : minus ⟶ minus}
    (α : p ⟶ q) :
    minusOrdinal.map (r ◁ α) =
      eqToHom (minusOrdinal_obj_comp r p) ≫
        MonoidalCategory.whiskerRight (minusOrdinal.map α) (minusOrdinal.obj r) ≫
          eqToHom (minusOrdinal_obj_comp r q).symm := by
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, eqToHom_unop, unop_whiskerRight, minusOrdinal_map]
  rw [dualCell_whiskerLeft]
  -- Exchanging minus with plus exposes the positive hom-category to rewriting.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    plusOrdinal_map_whiskerLeft]
  apply eq_of_heq
  -- Remove boundary transports after reducing the exchanged endpoint wrappers.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, eqToHom_comp_heq_iff,
    comp_eqToHom_heq_iff, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff]
  exact (congr_arg_heq
    (fun X : AugmentedSimplexCategory ↦
      MonoidalCategory.whiskerRight (plusOrdinal.map (dualCell α)) X)
    (congrArg unop (minusOrdinal_obj r))).symm

/-- Prepending a negative endopath appends its fixed ordinal block in the
opposite augmented simplex category. -/
theorem precomp_comp_minusOrdinal (r : minus ⟶ minus) :
    precomp minus r ⋙ minusOrdinal = minusOrdinal ⋙ tensorRight (minusOrdinal.obj r) :=
  CategoryTheory.Functor.ext (fun p ↦ minusOrdinal_obj_comp r p)
    (fun _ _ α ↦ minusOrdinal_map_whiskerLeft r α)

/-- Negative horizontal pasting is ordinal sum with reversed factors.
All cells and boundary paths are arbitrary, including empty paths. -/
theorem minusOrdinal_map_whiskerRight_comp_whiskerLeft {p q r s : minus ⟶ minus}
    (α : p ⟶ q) (β : r ⟶ s) :
    minusOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (minusOrdinal_obj_comp p r) ≫
        MonoidalCategory.tensorHom (minusOrdinal.map β) (minusOrdinal.map α) ≫
          eqToHom (minusOrdinal_obj_comp q s).symm := by
  rw [Functor.map_comp, minusOrdinal_map_whiskerRight, minusOrdinal_map_whiskerLeft,
    MonoidalCategory.tensorHom_def']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Negative ordinal interpretation identifies the full horizontal-composition
functor with opposite ordinal sum, with its two factors reversed. -/
theorem uncurry_precomposing_comp_minusOrdinal :
    Functor.uncurry.obj (precomposing minus minus minus) ⋙ minusOrdinal =
      (minusOrdinal.prod minusOrdinal) ⋙
        CategoryTheory.Prod.swap AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ ⋙
          tensor AugmentedSimplexCategoryᵒᵖ := by
  refine CategoryTheory.Functor.ext (fun p ↦ minusOrdinal_obj_comp p.1 p.2) ?_
  intro p q α
  exact minusOrdinal_map_whiskerRight_comp_whiskerLeft α.1 α.2

end TauCeti.WalkingAdjunction
