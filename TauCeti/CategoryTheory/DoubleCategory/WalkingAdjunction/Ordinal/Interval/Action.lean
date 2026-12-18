/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Mixed
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction.Gluing
public import TauCeti.AlgebraicTopology.SimplexCategory.CutDuality

/-!
# Negative paths act by gluing intervals

In the finite-ordinal interpretation of the walking adjunction, a negative
endopath acts on bottom-preserving ordinals by gluing its interval of cuts
on their left. Consequently right whiskering of a mixed cell by that path
glues the identity map of the interval to the mixed ordinal map.

The comparison is an equality of functors on all bottom-preserving ordinal
maps. It covers every negative endopath, including the empty path: its interval
has one vertex and acts as the identity. The factor order agrees with
diagrammatic path composition and retains the existing cut convention.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the bottom-vertex adjunction, Robin Carlier's Mathlib ordinal sum, and
the finite-ordinal cut duality.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory MonoidalCategory Opposite
open TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory
open TauCeti.SimplexCategory

/-- A negative endopath acts by gluing its interval of cuts on the left of
a bottom-preserving ordinal. The equality includes the action on every map. -/
theorem ordinalInterpretation_map_negative_eq_intervalBot (r : minus ⟶ minus) :
    (ordinalInterpretation.map r).toFunctor =
      ((Functor.const BotPreserving).obj (cut.obj (minusOrdinal.obj r))).prod'
        (𝟭 BotPreserving) ⋙ EndpointGluing.intervalBot := by
  obtain ⟨X, rfl⟩ := minusSimplex_obj_bijective.surjective r
  obtain ⟨X⟩ := X
  rw [← ofCard_card X, minusSimplex_obj_ofCard]
  generalize X.card = n
  simp only [minusOrdinal_obj_loopPow, cut_obj, card_ofCard]
  cases n with
  | zero =>
    -- rw does not identify the empty quiver path with the categorical identity.
    erw [Quiver.Path.loopPow_zero, ordinalInterpretation.map_id]
    exact EndpointGluing.intervalBot_zero.symm
  | succ n =>
    have hp : (g ≫ f).loopPow (n + 1) = g ≫ ((f ≫ g).loopPow n ≫ f) := by
      apply WalkingAdjunctionQuiver.length_injective
      dsimp only [CategoryStruct.comp]
      simp [Quiver.Path.length_comp, Quiver.Path.length_loopPow,
        TauCeti.WalkingAdjunction.f, TauCeti.WalkingAdjunction.g]
      omega
    rw [hp, ordinalInterpretation_map_g_comp_comp_f_eq,
      forgetBot_comp_tensorLeft_comp_adjoinBot, plusOrdinal_obj_loopPow, card_ofCard]

/-- Appending a negative path glues its interval of cuts to the mixed ordinal. -/
theorem botOrdinal_obj_comp_negative (p : plus ⟶ minus) (r : minus ⟶ minus) :
    botOrdinal.obj (p ≫ r) =
      EndpointGluing.intervalBot.obj (cut.obj (minusOrdinal.obj r), botOrdinal.obj p) := by
  rw [botOrdinal_obj, ordinalInterpretation.map_comp]
  -- rw does not unfold the named endpoints to identify their Cat homs with functors.
  erw [Cat.Hom.comp_obj, ordinalInterpretation_map_negative_eq_intervalBot]
  simp only [Functor.comp_obj, Functor.prod'_obj, Functor.const_obj_obj,
    Functor.id_obj, ← botOrdinal_obj]

/-- Right whiskering a mixed cell by any negative endopath glues its ordinal
map to the identity of that path's interval. Empty negative paths are allowed. -/
theorem botOrdinal_map_whiskerRight_negative {p q : plus ⟶ minus}
    (α : p ⟶ q) (r : minus ⟶ minus) :
    botOrdinal.map (α ▷ r) =
      eqToHom (botOrdinal_obj_comp_negative p r) ≫
        EndpointGluing.intervalBot.map (𝟙 (cut.obj (minusOrdinal.obj r)), botOrdinal.map α) ≫
          eqToHom (botOrdinal_obj_comp_negative q r).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [botOrdinal_map]
  exact ordinalInterpretation.map₂_whiskerRight_app_heq α r
    (((Functor.const BotPreserving).obj (cut.obj (minusOrdinal.obj r))).prod'
      (𝟭 BotPreserving) ⋙ EndpointGluing.intervalBot)
    (ordinalInterpretation_map_negative_eq_intervalBot r) .star

/-- The mixed ordinal interpretation intertwines negative right whiskering
with gluing the corresponding fixed interval, on objects and cells. -/
theorem postcomp_comp_botOrdinal_negative (r : minus ⟶ minus) :
    postcomp plus r ⋙ botOrdinal =
      botOrdinal ⋙
        ((Functor.const BotPreserving).obj (cut.obj (minusOrdinal.obj r))).prod'
          (𝟭 BotPreserving) ⋙ EndpointGluing.intervalBot := by
  refine CategoryTheory.Functor.ext (fun p ↦ botOrdinal_obj_comp_negative p r) ?_
  intro p q α
  exact botOrdinal_map_whiskerRight_negative α r

end TauCeti.WalkingAdjunction
