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
def minusOrdinal : (minus ⟶ minus) ⥤ AugmentedSimplexCategoryᵒᵖ :=
  dualHom minus minus ⋙ plusOrdinal.op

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
  rw [minusOrdinal_obj, swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]
  -- swap_minus identifies the exchanged endpoint with plus.
  exact congrArg op (plusOrdinal_obj_loopPow n)

/-- The cardinality of the opposite augmented ordinal of a negative endopath is half
its path length. -/
@[simp]
theorem card_minusOrdinal_obj (p : minus ⟶ minus) :
    (unop (minusOrdinal.obj p)).card = p.length / 2 := by
  have hp : p = (g ≫ f).loopPow (p.length / 2) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      have hp_mod : p.length % 2 = 0 := p.walkingAdjunction_length_mod_two
      have hlen : p.length = 2 * (p.length / 2) := by omega
      exact hlen.trans (length_gf_loopPow (p.length / 2)).symm)
  conv_lhs => rw [hp]
  rw [minusOrdinal_obj_loopPow, unop_op, card_ofCard]

/-- The opposite augmented ordinal of a negative endopath has cardinality half its path
length. -/
theorem minusOrdinal_obj_eq (p : minus ⟶ minus) :
    minusOrdinal.obj p = op (ofCard (p.length / 2)) := by
  rw [← card_minusOrdinal_obj p, _root_.AugmentedSimplexCategory.ofCard_card]

/-- A negative endopath of length `2 * (k + 1)` represents the opposite ordinal `[k]`. -/
theorem minusOrdinal_obj_eq_of_length {p : minus ⟶ minus} {k : ℕ}
    (h : p.length = 2 * (k + 1)) :
    minusOrdinal.obj p = op (_root_.AugmentedSimplexCategory.inclusion.obj ⦋k⦌) := by
  rw [minusOrdinal_obj_eq, h, _root_.AugmentedSimplexCategory.inclusion_obj, ← ofCard_succ]
  congr 2
  omega

/-- The negative empty path gives the opposite empty ordinal. -/
@[simp]
theorem minusOrdinal_obj_id : minusOrdinal.obj (𝟙 minus) = op .star := by
  rw [minusOrdinal_obj, swapPath_id]
  exact congrArg op plusOrdinal_obj_id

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
  exact (congrArg op (plusOrdinal_obj_comp (swapPath p) (swapPath q))).trans (op_tensorObj _ _)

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
  have hcomp := plusOrdinal.map_comp
    (eqToHom (swapPath_comp q r))
    (dualCell α ▷ swapPath r ≫ eqToHom (swapPath_comp p r).symm)
  have hcomp' := plusOrdinal.map_comp
    (dualCell α ▷ swapPath r) (eqToHom (swapPath_comp p r).symm)
  have hmap := hcomp.trans (congrArg (plusOrdinal.map (eqToHom (swapPath_comp q r)) ≫ ·) hcomp')
  have heq1 : plusOrdinal.map (eqToHom (swapPath_comp q r)) =
      eqToHom (congrArg plusOrdinal.obj (swapPath_comp q r)) :=
    eqToHom_map plusOrdinal (swapPath_comp q r)
  have heq2 : plusOrdinal.map (eqToHom (swapPath_comp p r).symm) =
      eqToHom (congrArg plusOrdinal.obj (swapPath_comp p r).symm) :=
    eqToHom_map plusOrdinal (swapPath_comp p r).symm
  have hmid : plusOrdinal.map (dualCell α ▷ swapPath r) ≍
      MonoidalCategory.whiskerLeft (plusOrdinal.obj (swapPath r))
        (plusOrdinal.map (dualCell α)) :=
    (heq_of_eq (plusOrdinal_map_whiskerRight (dualCell α) (swapPath r))).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  have hr := (congr_arg_heq
    (fun X : AugmentedSimplexCategory ↦
      MonoidalCategory.whiskerLeft X (plusOrdinal.map (dualCell α)))
    (congrArg unop (minusOrdinal_obj r))).symm
  apply eq_of_heq
  refine (heq_of_eq hmap).trans ?_
  rw [heq1, heq2]
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans (hmid.trans hr)

end TauCeti.WalkingAdjunction
