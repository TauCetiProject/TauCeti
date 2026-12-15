/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotAction
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotLeft

/-!
# Horizontal composition into the bottom-preserving hom-category

Horizontal composition of a positive endomorphism cell and a positive-to-negative
cell is bottom-preserving ordinal sum. The mixed ordinal is the first block,
and the positive ordinal is the second block, reversing diagrammatic path order.
The comparison is an equality of the full two-variable functors, together with
its formula on cells and explicit boundary transports. Positive paths may be empty.

The proof combines the two whiskering comparisons using functoriality of the
existing ordinal-sum functor; no new finite-order maps are constructed.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal sum in Mathlib through its bottom-preserving restriction,
and Mathlib's uncurrying of bicategorical composition.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory
open TauCeti.SimplexCategory
open scoped CategoryTheory.Prod

/-- Horizontal pasting into the mixed hom-category is bottom-preserving ordinal
sum, with reversed factors. Both cells are arbitrary, including empty positive
source or target paths. -/
theorem botOrdinal_map_whiskerRight_comp_whiskerLeft
    {p q : plus ⟶ plus} {r s : plus ⟶ minus} (α : p ⟶ q) (β : r ⟶ s) :
    botOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (botOrdinal_obj_comp p r) ≫
        BotPreserving.ordinalSum.map ((botOrdinal.map β) ×ₘ (plusOrdinal.map α)) ≫
          eqToHom (botOrdinal_obj_comp q s).symm := by
  -- State the left-whiskering comparison at the explicit path boundaries:
  -- its functor-object wrappers otherwise obstruct transport cancellation.
  have hβ : botOrdinal.map (q ◁ β) =
      eqToHom (botOrdinal_obj_comp q r) ≫
        BotPreserving.ordinalSum.map ((botOrdinal.map β) ×ₘ 𝟙 (plusOrdinal.obj q)) ≫
          eqToHom (botOrdinal_obj_comp q s).symm := botOrdinal_map_whiskerLeft q β
  rw [Functor.map_comp, botOrdinal_map_whiskerRight, hβ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc]
  simp

/-- The two-variable horizontal composition functor is intertwined with
bottom-preserving ordinal sum. The swap records diagrammatic factor order. -/
theorem uncurry_precomposing_comp_botOrdinal :
    Functor.uncurry.obj (precomposing plus plus minus) ⋙ botOrdinal =
      (plusOrdinal.prod botOrdinal) ⋙
        CategoryTheory.Prod.swap _ _ ⋙ BotPreserving.ordinalSum := by
  refine CategoryTheory.Functor.ext (fun X ↦ botOrdinal_obj_comp X.1 X.2) ?_
  intro X Y α
  exact botOrdinal_map_whiskerRight_comp_whiskerLeft α.1 α.2

end TauCeti.WalkingAdjunction
