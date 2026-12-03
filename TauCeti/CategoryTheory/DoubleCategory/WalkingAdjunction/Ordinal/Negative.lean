/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Whiskering
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Duality
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Negative ordinal interpretation and right whiskering

Exchanging the two generating arrows and reversing cells gives an interpretation
of negative endopaths in the opposite augmented simplex category. The path `(gf)ⁿ`
goes to the opposite ordinal with `n` elements, including the empty ordinal.
The generating counit becomes the opposite augmentation from the empty ordinal.

Concatenation reverses the factors of ordinal sum. Right whiskering by a negative
endopath fixes the first ordinal block and acts on the second. These formulas
hold for arbitrary cells and empty paths, with the boundary transports explicit.
The opposite category reverses the ordinal maps, while the order of the vertices
in each ordinal and the order of the arrows in each path are unchanged.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the cell-reversal functor and the positive ordinal interpretation, together
with Mathlib's monoidal structure on the opposite category and Robin Carlier's
ordinal-sum tensor product.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Opposite Simplicial
open TauCeti.AugmentedSimplexCategory

/-- Interpret negative endopaths as opposite augmented ordinals by reversing cells
and exchanging the generating arrows. The object map computes to index the cell formulas. -/
@[expose]
def minusOrdinal : (minus ⟶ minus) ⥤ AugmentedSimplexCategoryᵒᵖ where
  obj p := op (plusOrdinal.obj (swapPath p))
  map α := (plusOrdinal.map (dualCell α)).op
  map_id p := by
    apply Quiver.Hom.unop_inj
    erw [Quiver.Hom.unop_op, dualCell_id, plusOrdinal.map_id]
    rfl
  map_comp α β := by
    apply Quiver.Hom.unop_inj
    erw [Quiver.Hom.unop_op, dualCell_comp, plusOrdinal.map_comp]
    rfl

/-- The negative ordinal is the opposite of the ordinal of the exchanged path. -/
theorem minusOrdinal_obj (p : minus ⟶ minus) :
    minusOrdinal.obj p = op (plusOrdinal.obj (swapPath p)) := (rfl)

/-- Negative cells are interpreted by the reversed positive cells. -/
theorem minusOrdinal_map {p q : minus ⟶ minus} (α : p ⟶ q) :
    (minusOrdinal.map α).unop = plusOrdinal.map (dualCell α) := (rfl)

/-- An alternating negative endopath with `n` pairs gives an opposite ordinal
with `n` elements. -/
@[simp]
theorem minusOrdinal_obj_loopPow (n : ℕ) :
    minusOrdinal.obj ((g ≫ f).loopPow n) = op (ofCard n) := by
  have hp : swapPath ((g ≫ f).loopPow n) = (f ≫ g).loopPow n := by
    apply WalkingAdjunctionQuiver.length_injective
    exact (Prefunctor.length_mapPath swapQuiver _).trans (by
      -- Both generating pairs have length two, with the same free-path composition.
      erw [Quiver.Path.length_loopPow, Quiver.Path.length_loopPow]
      rfl)
  rw [minusOrdinal_obj, hp, plusOrdinal_obj_loopPow]

/-- The negative empty path gives the opposite empty ordinal. -/
@[simp]
theorem minusOrdinal_obj_id : minusOrdinal.obj (𝟙 minus) = op .star := by
  rw [minusOrdinal_obj, swapPath_id]
  erw [plusOrdinal_obj_id]

/-- The generating counit is the opposite of the unique map from the empty
ordinal to the singleton. -/
@[simp]
theorem minusOrdinal_map_counit :
    minusOrdinal.map counit =
      (WithInitial.starInitial.to (.of ⦋0⦌)).op := by
  apply Quiver.Hom.unop_inj
  rw [minusOrdinal_map, dualCell_counit]
  exact plusOrdinal_map_unit

/-- Interpreting negative path concatenation reverses ordinal-sum factors. -/
@[simp]
theorem minusOrdinal_obj_comp (p q : minus ⟶ minus) :
    minusOrdinal.obj (p ≫ q) = minusOrdinal.obj q ⊗ minusOrdinal.obj p := by
  simp only [minusOrdinal_obj, swapPath_comp]
  erw [plusOrdinal_obj_comp]
  exact op_tensorObj _ _

/-- Right whiskering a negative cell fixes the first ordinal block and acts on
the second in the opposite augmented simplex category. Empty paths are allowed
on all boundaries. -/
theorem minusOrdinal_map_whiskerRight {p q : minus ⟶ minus}
    (α : p ⟶ q) (r : minus ⟶ minus) :
    minusOrdinal.map (α ▷ r) =
      eqToHom (minusOrdinal_obj_comp p r) ≫
        (minusOrdinal.obj r ◁ minusOrdinal.map α) ≫
          eqToHom (minusOrdinal_obj_comp q r).symm := by
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, eqToHom_unop, unop_whiskerLeft, minusOrdinal_map]
  rw [dualCell_whiskerRight]
  -- The exchanged endpoints reduce to plus; erw aligns the hom-category instances.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    plusOrdinal_map_whiskerRight]
  apply eq_of_heq
  -- Remove only equality transports, then use the named object equation for the fixed block.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, eqToHom_comp_heq_iff,
    comp_eqToHom_heq_iff, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff]
  exact (congr_arg_heq
    (fun X : AugmentedSimplexCategory ↦ X ◁ plusOrdinal.map (dualCell α))
    (congrArg unop (minusOrdinal_obj r))).symm

end TauCeti.WalkingAdjunction
