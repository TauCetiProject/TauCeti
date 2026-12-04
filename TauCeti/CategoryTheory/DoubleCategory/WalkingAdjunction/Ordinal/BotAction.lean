/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Mixed

/-!
# Bottom-preserving ordinal sum and mixed right whiskering

A path from `plus` to `minus` acts on augmented ordinals by appending them to
its bottom-preserving ordinal. This identifies the right-whiskering component
of horizontal composition `hom(+,+) × hom(+,-) → hom(+,-)` with the existing
bottom-preserving ordinal-sum functor, as an equality of functors. The mixed path
is arbitrary, and the positive paths may be empty. Equality transports identify
the cell boundaries.

The mixed factor comes first in ordinal sum: path composition is diagrammatic,
and adjoining the left adjoint adds a new bottom vertex.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal sum in Mathlib through its restriction to
bottom-preserving maps, and the bottom-vertex adjunction.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory
open TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory
open TauCeti.SimplexCategory

/-- Every mixed path acts by right ordinal sum with its bottom-preserving ordinal,
as an equality of functors on all augmented ordinal maps. -/
theorem ordinalInterpretation_map_mixed_eq_ordinalSum (r : plus ⟶ minus) :
    (ordinalInterpretation.map r).toFunctor =
      ((Functor.const AugmentedSimplexCategory).obj (botOrdinal.obj r)).prod' (𝟭 _) ⋙
        BotPreserving.ordinalSum := by
  have hr := loopPow_comp_f_botOrdinal_obj r
  have hobj : botOrdinal.obj r =
      adjoinBot.obj (plusOrdinal.obj ((f ≫ g).loopPow (botOrdinal.obj r).obj.len)) := by
    conv_lhs => rw [← hr]
    exact botOrdinal_obj_comp_f _
  conv_lhs => rw [← hr]
  rw [ordinalInterpretation_map_comp_f_eq, tensorLeft_comp_adjoinBot]
  exact congrArg (fun X : BotPreserving ↦
    ((Functor.const AugmentedSimplexCategory).obj X).prod' (𝟭 _) ⋙
      BotPreserving.ordinalSum) hobj.symm

/-- Concatenating a positive path and a mixed path gives their ordinal sum,
with the mixed factor first. -/
@[simp]
theorem botOrdinal_obj_comp (p : plus ⟶ plus) (r : plus ⟶ minus) :
    botOrdinal.obj (p ≫ r) =
      BotPreserving.ordinalSum.obj (botOrdinal.obj r, plusOrdinal.obj p) := by
  rw [botOrdinal_obj, ordinalInterpretation.map_comp]
  -- Cat's object formula sees the concrete endpoint categories through their wrappers.
  erw [Cat.Hom.comp_obj, ordinalInterpretation_map_mixed_eq_ordinalSum]
  rfl

/-- Right whiskering a positive cell by any mixed path is ordinal sum of the
identity of its bottom-preserving ordinal with the positive ordinal map. -/
theorem botOrdinal_map_whiskerRight {p q : plus ⟶ plus}
    (α : p ⟶ q) (r : plus ⟶ minus) :
    botOrdinal.map (α ▷ r) =
      eqToHom (botOrdinal_obj_comp p r) ≫
        BotPreserving.ordinalSum.map (𝟙 (botOrdinal.obj r), plusOrdinal.map α) ≫
          eqToHom (botOrdinal_obj_comp q r).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [botOrdinal_map]
  exact ordinalInterpretation.map₂_whiskerRight_app_heq α r
    (((Functor.const AugmentedSimplexCategory).obj (botOrdinal.obj r)).prod' (𝟭 _) ⋙
      BotPreserving.ordinalSum) (ordinalInterpretation_map_mixed_eq_ordinalSum r) .star

/-- The ordinal interpretations intertwine postcomposition by a mixed path
with right ordinal sum by its bottom-preserving ordinal. -/
theorem postcomp_comp_botOrdinal (r : plus ⟶ minus) :
    postcomp plus r ⋙ botOrdinal =
      plusOrdinal ⋙
        ((Functor.const AugmentedSimplexCategory).obj (botOrdinal.obj r)).prod' (𝟭 _) ⋙
          BotPreserving.ordinalSum := by
  refine CategoryTheory.Functor.ext (fun p ↦ botOrdinal_obj_comp p r) ?_
  intro p q α
  exact botOrdinal_map_whiskerRight α r

end TauCeti.WalkingAdjunction
