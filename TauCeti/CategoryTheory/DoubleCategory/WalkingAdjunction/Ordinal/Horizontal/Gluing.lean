/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Gluing
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal
import TauCeti.CategoryTheory.EqToHom

/-!
# Mixed-to-positive horizontal composition as endpoint gluing

Horizontal composition of a positive-to-negative cell and a negative-to-positive cell is
endpoint gluing in reversed factor order: the top-preserving ordinal of the second factor
is glued at its greatest vertex to the least vertex of the bottom-preserving ordinal of the
first factor. The comparison is an equality of the full two-variable functors, together with
its left-whiskering and pasting formulas with explicit boundary transports.

For the base case of prepending the generating left adjoint `f`, left whiskering by `f`
reduces directly to the top-preserving ordinal map via `plusOrdinal_map_whiskerLeft_f`.
General mixed left whiskering then follows from right ordinal sum on top-preserving ordinals
via `wideSubcategoryInclusion_preservesTop_comp_tensorRight_eq_gluing`.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

This module uses Mathlib's ordinal sum on `AugmentedSimplexCategory` via endpoint gluing and its
right action.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Simplicial
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open _root_.AugmentedSimplexCategory MonoidalCategory

/-- Left whiskering fixes the bottom-preserving factor of endpoint gluing and
applies the top-preserving ordinal map to the other factor. -/
theorem plusOrdinal_map_whiskerLeft_mixed (p : plus ⟶ minus)
    {r s : minus ⟶ plus} (β : r ⟶ s) :
    plusOrdinal.map (p ◁ β) =
      eqToHom (plusOrdinal_obj_mixed_comp p r) ≫
        _root_.AugmentedSimplexCategory.inclusion.map
          (EndpointGluing.functor.map (topOrdinal.map β, 𝟙 (botOrdinal.obj p))) ≫
            eqToHom (plusOrdinal_obj_mixed_comp p s).symm := by
  obtain ⟨p', hp'⟩ := postcomp_f_obj_bijective.surjective p
  rw [postcomp_obj] at hp'
  subst hp'
  -- Reassociate, express whiskering as right tensor, apply the base case f ◁ β,
  -- identify right tensor with gluing, then transport the bottom ordinal.
  have hwhisk : (p' ≫ f) ◁ β ≍ p' ◁ (f ◁ β) := by
    rw [Bicategory.comp_whiskerLeft]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    -- Removing the strict associator transports leaves reflexive heterogeneous equality.
    rfl
  have h1 : plusOrdinal.map ((p' ≫ f) ◁ β) ≍ plusOrdinal.map (p' ◁ (f ◁ β)) :=
    plusOrdinal.map_heq (Strict.assoc p' f r) (Strict.assoc p' f s) hwhisk
  have h2 : plusOrdinal.map (p' ◁ (f ◁ β)) ≍
      (tensorRight (plusOrdinal.obj p')).map (plusOrdinal.map (f ◁ β)) := by
    rw [plusOrdinal_map_whiskerLeft]
    simp only [Functor.flip_obj_map, curriedTensor_map_app, eqToHom_comp_heq_iff,
      comp_eqToHom_heq_iff]
    -- The map field of tensorRight is definitionally whiskerRight.
    rfl
  have hfβ : plusOrdinal.map (f ◁ β) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map β).hom := by
    rw [plusOrdinal_map_whiskerLeft_f]
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rfl
  have h3 := (tensorRight (plusOrdinal.obj p')).map_heq
    (plusOrdinal_obj_f_comp r) (plusOrdinal_obj_f_comp s) hfβ
  have hgluing := Functor.congr_hom
    (wideSubcategoryInclusion_preservesTop_comp_tensorRight_eq_gluing (plusOrdinal.obj p'))
    (topOrdinal.map β)
  have h4 : (tensorRight (plusOrdinal.obj p')).map
        (_root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map β).hom) ≍
      _root_.AugmentedSimplexCategory.inclusion.map
        (EndpointGluing.functor.map (Prod.mkHom (topOrdinal.map β)
          (𝟙 (adjoinBot.obj (plusOrdinal.obj p'))))) :=
    (heq_of_eq hgluing).trans (by
      simp only [Functor.comp_map, Functor.prod'_map, Functor.id_map, Functor.const_obj_map,
        eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
      -- Functor.prod' uses pairs of maps; Prod.mkHom is definitionally that pair.
      rfl)
  have hbot : adjoinBot.obj (plusOrdinal.obj p') = botOrdinal.obj (p' ≫ f) :=
    (botOrdinal_obj_comp_f p').symm
  have h5 := congr_arg_heq
    (fun Z : BotPreserving ↦ _root_.AugmentedSimplexCategory.inclusion.map
      (EndpointGluing.functor.map (Prod.mkHom (topOrdinal.map β) (𝟙 Z)))) hbot
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- The ordinal interpretations intertwine precomposition by any
positive-to-negative path with endpoint gluing by its bottom ordinal. -/
theorem precomp_comp_plusOrdinal_mixed (p : plus ⟶ minus) :
    precomp plus p ⋙ plusOrdinal =
      topOrdinal ⋙
        (𝟭 TopPreserving).prod' ((Functor.const TopPreserving).obj (botOrdinal.obj p)) ⋙
          EndpointGluing.functor ⋙ _root_.AugmentedSimplexCategory.inclusion := by
  refine CategoryTheory.Functor.ext (fun r ↦ plusOrdinal_obj_mixed_comp p r) ?_
  intro r s β
  exact plusOrdinal_map_whiskerLeft_mixed p β

/-- Horizontal pasting of mixed cells into positive endopaths is endpoint gluing
in reversed factor order. Both cells and all four mixed boundary paths are arbitrary. -/
theorem plusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed
    {p q : plus ⟶ minus} {r s : minus ⟶ plus} (α : p ⟶ q) (β : r ⟶ s) :
    plusOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (plusOrdinal_obj_mixed_comp p r) ≫
        _root_.AugmentedSimplexCategory.inclusion.map
          (EndpointGluing.functor.map (topOrdinal.map β, botOrdinal.map α)) ≫
            eqToHom (plusOrdinal_obj_mixed_comp q s).symm := by
  rw [Functor.map_comp, plusOrdinal_map_whiskerRight_mixed, plusOrdinal_map_whiskerLeft_mixed]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp]
  simp only [prod_comp, Category.id_comp, Category.comp_id]

/-- The two-variable horizontal composition functor from the two mixed hom-categories
to positive endopaths is intertwined with endpoint gluing. The swap records
diagrammatic factor order. -/
theorem uncurry_precomposing_comp_plusOrdinal_mixed :
    Functor.uncurry.obj (precomposing plus minus plus) ⋙ plusOrdinal =
      (botOrdinal.prod topOrdinal) ⋙
        CategoryTheory.Prod.swap _ _ ⋙
          EndpointGluing.functor ⋙ _root_.AugmentedSimplexCategory.inclusion := by
  refine CategoryTheory.Functor.ext (fun X ↦ plusOrdinal_obj_mixed_comp X.1 X.2) ?_
  intro X Y α
  exact plusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed α.1 α.2

end TauCeti.WalkingAdjunction
