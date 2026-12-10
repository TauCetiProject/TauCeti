/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Bot
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex.Ordinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.Interval.Bot

/-!
# Realization of interval gluing into bottom-preserving walking-adjunction cells

Realizing horizontal composition of a positive-to-negative cell and a negative endomorphism
cell into `hom(+,-)` of the Schanuel–Street walking adjunction intertwines both
`EndpointGluing.intervalBot` and the dualized opposite left ordinal sum
`TopPreserving.ordinalSum.op` with horizontal composition in reversed factor order.

The comparisons hold on the full two-variable composition functors, objects, arbitrary pairs of
morphisms, and both one-variable whiskering specializations, covering empty negative endopaths
as well as the one-vertex ordinals `[0]`.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal sum in Mathlib, Fernando Chu's `IsoCat` cancellation API in Mathlib,
and Tau Ceti's endpoint gluing, cut duality, and finite-order top/bottom duality.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Opposite Simplicial
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

/-! ### Negative-on-right composition via interval gluing -/

/-- Realization carries bottom-interval gluing to the full horizontal composition functor
`hom(+,-) × hom(-,-) → hom(+,-)`, reversing its factors and converting intervals via `uncut`. -/
theorem intervalBot_comp_botSimplex :
    EndpointGluing.intervalBot ⋙ botSimplex =
      ((uncut ⋙ minusSimplex).prod botSimplex) ⋙
        CategoryTheory.Prod.swap (minus ⟶ minus) (plus ⟶ minus) ⋙
          Functor.uncurry.obj (precomposing plus minus minus) := by
  apply botSimplexIso.symm.comp_functor_injective
  simp only [IsoCat.symm_functor, botSimplexIso_inverse_eq_botOrdinal]
  rw [Functor.assoc, botSimplex_comp_botOrdinal, Functor.comp_id,
    Functor.assoc, Functor.assoc, uncurry_precomposing_comp_botOrdinal_eq_intervalBot]
  have hcut : (uncut ⋙ minusSimplex) ⋙ (minusOrdinal ⋙ cut) = 𝟭 EndpointPreserving := by
    rw [Functor.assoc, ← Functor.assoc minusSimplex, minusSimplex_comp_minusOrdinal,
      Functor.id_comp, uncut_comp_cut]
  -- The two swaps cancel, product composition is componentwise, and the product of
  -- identity functors followed by interval gluing is definitionally interval gluing.
  exact (congrArg₂ (fun H J ↦ H.prod J ⋙ EndpointGluing.intervalBot)
    hcut botSimplex_comp_botOrdinal).symm

/-- Realizing bottom-interval gluing gives the realized mixed path composed with the
negative realization of the uncut interval. -/
theorem botSimplex_obj_intervalBot (I : EndpointPreserving) (X : BotPreserving) :
    botSimplex.obj (EndpointGluing.intervalBot.obj (I, X)) =
      botSimplex.obj X ≫ minusSimplex.obj (uncut.obj I) :=
  Functor.congr_obj intervalBot_comp_botSimplex (I, X)

/-- Realizing a bottom-interval gluing of maps is horizontal pasting of the realized mixed
cell and the uncut negative cell in reversed order, with explicit boundary transports. -/
@[simp]
theorem botSimplex_map_intervalBot {I J : EndpointPreserving} {X Y : BotPreserving}
    (α : I ⟶ J) (β : X ⟶ Y) :
    botSimplex.map (EndpointGluing.intervalBot.map (α ×ₘ β)) =
      eqToHom (botSimplex_obj_intervalBot I X) ≫
        (botSimplex.map β ▷ minusSimplex.obj (uncut.obj I) ≫
          botSimplex.obj Y ◁ minusSimplex.map (uncut.map α)) ≫
            eqToHom (botSimplex_obj_intervalBot J Y).symm :=
  Functor.congr_hom intervalBot_comp_botSimplex (α ×ₘ β)

/-- Realizing bottom-interval gluing with a fixed interval on the left is right whiskering
of the realized mixed cell by the realized uncut negative path. -/
theorem botSimplex_map_intervalBot_id_left (I : EndpointPreserving)
    {X Y : BotPreserving} (β : X ⟶ Y) :
    botSimplex.map (EndpointGluing.intervalBot.map (𝟙 I ×ₘ β)) =
      eqToHom (botSimplex_obj_intervalBot I X) ≫
        botSimplex.map β ▷ minusSimplex.obj (uncut.obj I) ≫
          eqToHom (botSimplex_obj_intervalBot I Y).symm := by
  simpa only [uncut.map_id, minusSimplex.map_id, Bicategory.whiskerLeft_id,
    Category.comp_id] using botSimplex_map_intervalBot (𝟙 I) β

/-- Realizing bottom-interval gluing with a fixed bottom-preserving ordinal on the right is
left whiskering of the realized uncut negative cell by the realized mixed path. -/
theorem botSimplex_map_intervalBot_id_right {I J : EndpointPreserving}
    (α : I ⟶ J) (X : BotPreserving) :
    botSimplex.map (EndpointGluing.intervalBot.map (α ×ₘ 𝟙 X)) =
      eqToHom (botSimplex_obj_intervalBot I X) ≫
        botSimplex.obj X ◁ minusSimplex.map (uncut.map α) ≫
          eqToHom (botSimplex_obj_intervalBot J X).symm := by
  simpa only [botSimplex.map_id, Bicategory.id_whiskerRight, Category.id_comp] using
    botSimplex_map_intervalBot α (𝟙 X)

/-- Fixing the interval in bottom-interval gluing realizes to postcomposition by the
realized uncut negative path. -/
theorem intervalBot_const_left_comp_botSimplex (I : EndpointPreserving) :
    ((Functor.const BotPreserving).obj I).prod' (𝟭 BotPreserving) ⋙
        EndpointGluing.intervalBot ⋙ botSimplex =
      botSimplex ⋙ postcomp plus (minusSimplex.obj (uncut.obj I)) :=
  CategoryTheory.Functor.ext (fun X ↦ botSimplex_obj_intervalBot I X)
    (fun _ _ β ↦ botSimplex_map_intervalBot_id_left I β)

/-- Fixing the bottom-preserving ordinal in bottom-interval gluing realizes to uncut
negative realization followed by precomposition with the realized mixed path. -/
theorem intervalBot_const_right_comp_botSimplex (X : BotPreserving) :
    (𝟭 EndpointPreserving).prod' ((Functor.const EndpointPreserving).obj X) ⋙
        EndpointGluing.intervalBot ⋙ botSimplex =
      (uncut ⋙ minusSimplex) ⋙ precomp minus (botSimplex.obj X) :=
  CategoryTheory.Functor.ext (fun I ↦ botSimplex_obj_intervalBot I X)
    (fun _ _ α ↦ botSimplex_map_intervalBot_id_right α X)

/-! ### Negative-on-right composition via opposite top-preserving ordinal action -/

/-- Realization carries the dualized opposite top-preserving ordinal action to the full
horizontal composition functor `hom(+,-) × hom(-,-) → hom(+,-)`, reversing its factors. -/
theorem topPreservingOrdinalSum_op_comp_topPreservingOpToBotPreserving_comp_botSimplex :
    (((𝟭 AugmentedSimplexCategoryᵒᵖ).prod botPreservingToTopPreservingOp) ⋙
      (prodOpEquiv AugmentedSimplexCategory TopPreserving).inverse ⋙
        TopPreserving.ordinalSum.op ⋙ topPreservingOpToBotPreserving) ⋙ botSimplex =
      (minusSimplex.prod botSimplex) ⋙
        CategoryTheory.Prod.swap (minus ⟶ minus) (plus ⟶ minus) ⋙
          Functor.uncurry.obj (precomposing plus minus minus) := by
  have hbridge :
      ((𝟭 AugmentedSimplexCategoryᵒᵖ).prod botPreservingToTopPreservingOp) ⋙
          (prodOpEquiv AugmentedSimplexCategory TopPreserving).inverse ⋙
            TopPreserving.ordinalSum.op ⋙ topPreservingOpToBotPreserving =
        cut.prod (𝟭 BotPreserving) ⋙ EndpointGluing.intervalBot := by
    rw [EndpointGluing.ordinalSum_op_comp_topPreservingOpToBotPreserving_eq_intervalBot]
    -- The product-op equivalence cancels definitionally, and products compose componentwise.
    exact congrArg (fun H ↦ cut.prod H ⋙ EndpointGluing.intervalBot)
      botPreservingToTopPreservingOp_comp_topPreservingOpToBotPreserving
  rw [hbridge, Functor.assoc, intervalBot_comp_botSimplex]
  have hcut : cut ⋙ (uncut ⋙ minusSimplex) = minusSimplex := by
    rw [← Functor.assoc, cut_comp_uncut, Functor.id_comp]
  -- Composing the product functors is componentwise, with an identity on the bottom factor.
  exact congrArg (fun H ↦ H.prod botSimplex ⋙
    CategoryTheory.Prod.swap (minus ⟶ minus) (plus ⟶ minus) ⋙
      Functor.uncurry.obj (precomposing plus minus minus)) hcut

end TauCeti.WalkingAdjunction
