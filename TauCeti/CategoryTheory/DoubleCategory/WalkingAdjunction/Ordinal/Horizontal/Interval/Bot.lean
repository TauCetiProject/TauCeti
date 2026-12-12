/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Interval.Action
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Interval.Left
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing.Duality

/-!
# Positive-to-negative horizontal composition with negative endomorphisms

Horizontal composition of a positive-to-negative cell and a negative endomorphism cell in
the walking adjunction corresponds to gluing the cut interval of the negative endopath
onto the left of the bottom-preserving ordinal of the mixed path, with diagrammatic factor
order reversed. Via finite-order Galois duality and cut duality, this also equals the
dualized opposite left ordinal sum `TopPreserving.ordinalSum.op`.

The comparisons hold for arbitrary cells and empty negative endopaths, giving the full
two-variable functor equalities in both the interval-gluing and dualized ordinal-sum
presentations.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal sum in Mathlib through `TopPreserving.ordinalSum`, together
with `EndpointGluing.intervalBot` and finite-order Galois duality.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

/-- Horizontal pasting of a positive-to-negative cell and a negative endocell acts by
`EndpointGluing.intervalBot` in reversed factor order. -/
theorem botOrdinal_map_whiskerRight_comp_whiskerLeft_eq_intervalBot
    {p q : plus ⟶ minus} {r s : minus ⟶ minus} (α : p ⟶ q) (β : r ⟶ s) :
    botOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (botOrdinal_obj_comp_negative p r) ≫
        EndpointGluing.intervalBot.map (cut.map (minusOrdinal.map β), botOrdinal.map α) ≫
          eqToHom (botOrdinal_obj_comp_negative q s).symm := by
  rw [Functor.map_comp, botOrdinal_map_whiskerRight_negative, botOrdinal_map_whiskerLeft_minus]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc]
  simp

/-- The full two-variable horizontal composition functor
`hom(+,-) × hom(-,-) ⥤ hom(+,-)` agrees with `EndpointGluing.intervalBot` on the
cut interval and bottom-preserving ordinal, in reversed factor order. -/
theorem uncurry_precomposing_comp_botOrdinal_eq_intervalBot :
    Functor.uncurry.obj (precomposing plus minus minus) ⋙ botOrdinal =
      (botOrdinal.prod (minusOrdinal ⋙ cut)) ⋙
        CategoryTheory.Prod.swap _ _ ⋙ EndpointGluing.intervalBot := by
  refine CategoryTheory.Functor.ext (fun X ↦ botOrdinal_obj_comp_negative X.1 X.2) ?_
  intro X Y α
  exact botOrdinal_map_whiskerRight_comp_whiskerLeft_eq_intervalBot α.1 α.2

/-- The full two-variable horizontal composition functor
`hom(+,-) × hom(-,-) ⥤ hom(+,-)` agrees with the dualized opposite left ordinal action. -/
theorem uncurry_precomposing_comp_botOrdinal_negative :
    Functor.uncurry.obj (precomposing plus minus minus) ⋙ botOrdinal =
      (botOrdinal.prod minusOrdinal) ⋙ CategoryTheory.Prod.swap _ _ ⋙
        (𝟭 AugmentedSimplexCategoryᵒᵖ).prod botPreservingToTopPreservingOp ⋙
          (prodOpEquiv AugmentedSimplexCategory TopPreserving).inverse ⋙
            TopPreserving.ordinalSum.op ⋙ topPreservingOpToBotPreserving := by
  rw [uncurry_precomposing_comp_botOrdinal_eq_intervalBot,
    EndpointGluing.ordinalSum_op_comp_topPreservingOpToBotPreserving_eq_intervalBot]
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨p, r⟩
    simp
  · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨α, _⟩
    have hbot : topPreservingOpToBotPreserving.map
        (botPreservingToTopPreservingOp.map (botOrdinal.map α)) = botOrdinal.map α :=
      eq_of_heq (Functor.hcongr_hom
        botPreservingToTopPreservingOp_comp_topPreservingOpToBotPreserving (botOrdinal.map α))
    -- Unfolding the functor compositions, products, and `op`/`unop` wrappers definitionally,
    -- the goal equates `EndpointGluing.intervalBot.map` on `(cut.map (minusOrdinal.map β),
    -- botOrdinal.map α)` with the same map after applying the inverse duality pair on the right.
    exact heq_of_eq (congrArg EndpointGluing.intervalBot.map (Prod.ext rfl hbot.symm))

end TauCeti.WalkingAdjunction
