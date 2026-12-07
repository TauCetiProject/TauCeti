/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Bot
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.Mixed

/-!
# Realization of bottom-preserving ordinal sum

Bottom-preserving ordinal sum realizes to horizontal composition of a positive
endopath and a positive-to-negative path in the walking adjunction, with the
ordinal factors reversed. This gives the realization direction of the comparison
on the full two-variable functor, objects, and arbitrary pairs of ordinal maps.
The augmented factor may be empty, and the bottom-preserving factor may be the
one-vertex ordinal, realizing to the generating left adjoint.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal sum in Mathlib through its bottom-preserving
restriction and Fernando Chu's strict category isomorphism cancellation API.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Simplicial
open TauCeti.SimplexCategory
open scoped CategoryTheory.Prod

/-- Realization carries bottom-preserving ordinal sum to the full horizontal
composition functor, reversing its mixed and augmented factors. -/
theorem ordinalSum_comp_botSimplex :
    BotPreserving.ordinalSum ⋙ botSimplex =
      (botSimplex.prod plusSimplex) ⋙
        CategoryTheory.Prod.swap (plus ⟶ minus) (plus ⟶ plus) ⋙
          Functor.uncurry.obj (precomposing plus plus minus) := by
  apply botSimplexIso.symm.comp_functor_injective
  simp only [IsoCat.symm_functor, botSimplexIso_inverse_eq_botOrdinal]
  rw [Functor.assoc, botSimplex_comp_botOrdinal, Functor.comp_id,
    Functor.assoc, Functor.assoc, uncurry_precomposing_comp_botOrdinal]
  -- The two swaps cancel, leaving the product of the two strict inverse laws.
  exact (congrArg₂ (fun H J ↦ H.prod J ⋙ BotPreserving.ordinalSum)
    botSimplex_comp_botOrdinal plusSimplex_comp_plusOrdinal).symm

/-- Realizing the ordinal sum of a bottom-preserving ordinal and an augmented
ordinal gives their realized paths composed in reversed order. -/
@[simp]
theorem botSimplex_obj_ordinalSum (X : BotPreserving) (R : AugmentedSimplexCategory) :
    botSimplex.obj (BotPreserving.ordinalSum.obj (X, R)) =
      plusSimplex.obj R ≫ botSimplex.obj X :=
  Functor.congr_obj ordinalSum_comp_botSimplex (X, R)

/-- Realizing a bottom-preserving ordinal sum of maps is horizontal pasting of
the realized cells in reversed order, with explicit boundary transports. -/
@[simp]
theorem botSimplex_map_ordinalSum {X Y : BotPreserving} {R S : AugmentedSimplexCategory}
    (α : X ⟶ Y) (β : R ⟶ S) :
    botSimplex.map (BotPreserving.ordinalSum.map (α ×ₘ β)) =
      eqToHom (botSimplex_obj_ordinalSum X R) ≫
        (plusSimplex.map β ▷ botSimplex.obj X ≫
          plusSimplex.obj S ◁ botSimplex.map α) ≫
            eqToHom (botSimplex_obj_ordinalSum Y S).symm :=
  Functor.congr_hom ordinalSum_comp_botSimplex (α ×ₘ β)

end TauCeti.WalkingAdjunction
