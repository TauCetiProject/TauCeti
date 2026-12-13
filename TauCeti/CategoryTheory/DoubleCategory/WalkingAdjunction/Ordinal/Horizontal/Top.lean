/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotAction
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotLeft
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal

/-!
# Negative-to-positive horizontal composition in ordinals

Composition of a negative endopath with a negative-to-positive path is the
opposite ordinal action on top-preserving maps. Reverse cells to obtain
bottom-preserving ordinal sum, and then take right adjoints. The formulas
include arbitrary cells and empty negative endopaths. Both whiskering formulas
and the full two-variable functor comparison retain the boundary transports.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse cell reversal, finite-order adjoint duality, and Robin Carlier's ordinal sum.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite
open TauCeti.SimplexCategory
open scoped CategoryTheory.Prod

/-- Negative-to-positive path composition is the opposite ordinal action. -/
-- Use explicitly, preserving the normal-form simp lemmas for alternating powers.
theorem topOrdinal_obj_comp (p : minus ⟶ minus) (r : minus ⟶ plus) :
    topOrdinal.obj (p ≫ r) =
      (botPreservingToTopPreservingOp.obj (BotPreserving.ordinalSum.obj
        (topPreservingOpToBotPreserving.obj (op (topOrdinal.obj r)),
          (minusOrdinal.obj p).unop))).unop := by
  rw [topOrdinal_obj, swapPath_comp]
  -- Exchanging the named endpoints makes the mixed bottom composition formula apply.
  erw [botOrdinal_obj_comp]
  rfl

/-- Right whiskering a negative cell acts on the opposite augmented factor. -/
theorem topOrdinal_map_whiskerRight {p q : minus ⟶ minus}
    (α : p ⟶ q) (r : minus ⟶ plus) :
    topOrdinal.map (α ▷ r) = eqToHom (topOrdinal_obj_comp p r) ≫
      (botPreservingToTopPreservingOp.map (BotPreserving.ordinalSum.map
        (𝟙 (topPreservingOpToBotPreserving.obj (op (topOrdinal.obj r))) ×ₘ
          (minusOrdinal.map α).unop))).unop ≫
        eqToHom (topOrdinal_obj_comp q r).symm := by
  rw [topOrdinal_map, dualCell_whiskerRight]
  -- Normalize swapped object indices in the dependent hom-category instances.
  dsimp only [swap]
  -- Reduce exchanged endpoints before applying the bottom interpretation's functor laws.
  erw [botOrdinal.map_comp, botOrdinal.map_comp, eqToHom_map, eqToHom_map,
    botOrdinal_map_whiskerRight]
  dsimp only [swap]
  simp only [Functor.map_comp, eqToHom_map, unop_comp, eqToHom_unop,
    minusOrdinal_map]
  apply eq_of_heq
  -- The comparison maps differ only by their equality-transport boundaries.
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rfl

/-- Left whiskering a top cell fixes the opposite augmented factor. -/
theorem topOrdinal_map_whiskerLeft (r : minus ⟶ minus)
    {p q : minus ⟶ plus} (α : p ⟶ q) :
    topOrdinal.map (r ◁ α) = eqToHom (topOrdinal_obj_comp r p) ≫
      (botPreservingToTopPreservingOp.map (BotPreserving.ordinalSum.map
        (topPreservingOpToBotPreserving.map (topOrdinal.map α).op ×ₘ
          𝟙 (minusOrdinal.obj r).unop))).unop ≫
        eqToHom (topOrdinal_obj_comp r q).symm := by
  rw [topOrdinal_map, dualCell_whiskerLeft]
  -- Normalize swapped object indices in the dependent hom-category instances.
  dsimp only [swap]
  -- Reduce exchanged endpoints to match the mixed bottom left-whiskering formula.
  erw [botOrdinal.map_comp, botOrdinal.map_comp, eqToHom_map, eqToHom_map,
    botOrdinal_map_whiskerLeft]
  erw [botPreservingToTopPreservingOp.map_comp,
    botPreservingToTopPreservingOp.map_comp, botPreservingToTopPreservingOp.map_comp,
    botPreservingToTopPreservingOp.map_comp]
  simp only [eqToHom_map, unop_comp, eqToHom_unop,
    topPreservingOpToBotPreserving_map_topOrdinal_map]
  erw [eqToHom_map, eqToHom_map]
  simp only [eqToHom_unop]
  apply eq_of_heq
  -- Removing the transports identifies the same ordinal sum and its right adjoint.
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rfl

/-- Horizontal pasting with a negative endocell is opposite ordinal action on a top map. -/
theorem topOrdinal_map_whiskerRight_comp_whiskerLeft
    {p q : minus ⟶ minus} {r s : minus ⟶ plus} (α : p ⟶ q) (β : r ⟶ s) :
    topOrdinal.map (α ▷ r ≫ q ◁ β) = eqToHom (topOrdinal_obj_comp p r) ≫
      (botPreservingToTopPreservingOp.map (BotPreserving.ordinalSum.map
        (topPreservingOpToBotPreserving.map (topOrdinal.map β).op ×ₘ
          (minusOrdinal.map α).unop))).unop ≫
        eqToHom (topOrdinal_obj_comp q s).symm := by
  rw [Functor.map_comp, topOrdinal_map_whiskerRight, topOrdinal_map_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff]
  rw [← Category.assoc, comp_eqToHom_heq_iff]
  apply heq_of_eq
  rw [← unop_comp, ← Functor.map_comp, ← Functor.map_comp]
  simp only [prod_comp,
    Category.id_comp, Category.comp_id]

/-- The full two-variable composition functor agrees with opposite ordinal action. -/
theorem uncurry_precomposing_comp_topOrdinal :
    (Functor.uncurry.obj (precomposing minus minus plus)) ⋙ topOrdinal =
      minusOrdinal.prod topOrdinal ⋙ CategoryTheory.Prod.swap _ _ ⋙
        topPreservingOpToBotPreserving.rightOp.prod (𝟭 _) ⋙
          (prodOpEquiv BotPreserving AugmentedSimplexCategory).inverse ⋙
            BotPreserving.ordinalSum.op ⋙ botPreservingToTopPreservingOp.leftOp := by
  refine CategoryTheory.Functor.ext (fun X ↦ topOrdinal_obj_comp X.1 X.2) ?_
  intro X Y α
  exact topOrdinal_map_whiskerRight_comp_whiskerLeft α.1 α.2

end TauCeti.WalkingAdjunction
