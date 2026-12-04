/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.BotOrdinal
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.OrdinalSum

/-!
# Left whiskering of bottom-preserving ordinal maps

Prepending a positive endopath to a mixed path appends its ordinal as a fixed
right block. On cells this applies the bottom-preserving map to the first block
and fixes the second block. The comparison is an equality of functors, including
empty positive paths and arbitrary mixed cells.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal-sum tensor product in Mathlib. Appending `g`
forgets bottom preservation, reducing the comparison to positive left whiskering.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory
open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory
open _root_.AugmentedSimplexCategory _root_.SimplexCategory
open scoped CategoryTheory.Prod

/-- Prepending a positive endopath acts on mixed ordinals by appending a fixed
right block, on both objects and maps. The positive endopath may be empty. -/
theorem precomp_comp_botOrdinal (r : plus ⟶ plus) :
    precomp minus r ⋙ botOrdinal =
      botOrdinal.prod' ((Functor.const (plus ⟶ minus)).obj (plusOrdinal.obj r)) ⋙
        BotPreserving.ordinalSum := by
  have hobj (p : plus ⟶ minus) :
      forgetBot.obj (botOrdinal.obj (r ≫ p)) =
        forgetBot.obj (botOrdinal.obj p) ⊗ plusOrdinal.obj r := by
    rw [← plusOrdinal_obj_comp_g, Category.assoc, plusOrdinal_obj_comp,
      plusOrdinal_obj_comp_g]
  have heq (p : plus ⟶ minus) : botOrdinal.obj (r ≫ p) =
      BotPreserving.ordinalSum.obj (botOrdinal.obj p, plusOrdinal.obj r) := by
    apply WideSubcategory.ext
    apply WithInitial.of.inj
    exact (hobj p).trans (inclusion_obj_ordinalSumRightObj _ _).symm
  refine CategoryTheory.Functor.ext heq ?_
  intro p q α
  -- Normalize the precomposition and product-functor wrappers so the boundary
  -- equations have their stated types at rewriting transparency.
  change botOrdinal.map (r ◁ α) = eqToHom (heq p) ≫
    BotPreserving.ordinalSum.map ((botOrdinal.map α) ×ₘ 𝟙 (plusOrdinal.obj r)) ≫
      eqToHom (heq q).symm
  let : forgetBot.Faithful :=
    inferInstanceAs (wideSubcategoryInclusion _ ⋙ inclusion).Faithful
  apply forgetBot.map_injective
  have h := congrArg plusOrdinal.map (whisker_assoc r α g)
  simp only [Functor.map_comp, Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, eqToHom_map, plusOrdinal_map_whiskerRight_g,
    plusOrdinal_map_whiskerLeft] at h
  have hs : forgetBot.map (BotPreserving.ordinalSum.map
      ((botOrdinal.map α) ×ₘ 𝟙 (plusOrdinal.obj r))) =
      eqToHom (inclusion_obj_ordinalSumRightObj (botOrdinal.obj p).obj _) ≫
        (forgetBot.map (botOrdinal.map α) ⊗ₘ 𝟙 (plusOrdinal.obj r)) ≫
          eqToHom (inclusion_obj_ordinalSumRightObj (botOrdinal.obj q).obj _).symm :=
    inclusion_map_ordinalSumRight (botOrdinal.map α).hom (𝟙 (plusOrdinal.obj r))
  -- Forgetting the endpoint condition identifies the desired maps with the
  -- augmented ordinal maps above; all boundary changes are equality transports.
  simp only [Functor.map_comp, eqToHom_map]
  rw [hs]
  -- The ordinal-sum comparison uses inclusion.obj while forgetBot uses the
  -- same ordinal through a wide-subcategory wrapper.
  erw [MonoidalCategory.tensorHom_id]
  apply eq_of_heq
  -- The comparison's tensor endpoints use inclusion; normalize them to
  -- forgetBot before eliminating their equality transports.
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff,
    heq_comp_eqToHom_iff]
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h
  have hh := heq_of_eq h
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at hh ⊢
  exact hh

/-- Left whiskering applies the mixed ordinal map to the first block and fixes
the positive ordinal block. The displayed transports come from the equality
of the full precomposition functors. -/
theorem botOrdinal_map_whiskerLeft (r : plus ⟶ plus) {p q : plus ⟶ minus}
    (α : p ⟶ q) :
    botOrdinal.map (r ◁ α) =
      eqToHom (Functor.congr_obj (precomp_comp_botOrdinal r) p) ≫
        BotPreserving.ordinalSum.map ((botOrdinal.map α) ×ₘ 𝟙 (plusOrdinal.obj r)) ≫
          eqToHom (Functor.congr_obj (precomp_comp_botOrdinal r) q).symm :=
  Functor.congr_hom (precomp_comp_botOrdinal r) α

end TauCeti.WalkingAdjunction
