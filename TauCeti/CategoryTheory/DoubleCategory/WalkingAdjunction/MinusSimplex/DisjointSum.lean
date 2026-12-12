/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex.Ordinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Top
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.DisjointSum

/-!
# Realization of disjoint ordinal sum into negative walking-adjunction cells

Realizing the disjoint ordinal sum `botTopOrdinalSum ⋙ uncut` via `minusSimplex`
agrees with two-variable horizontal composition `hom(-,+) × hom(+,-) ⥤ hom(-,-)`
in the Schanuel–Street walking adjunction, reversing the diagrammatic order of the
two mixed factors. Equivalently, realizing opposite endpoint gluing
`EndpointGluing.functor.op ⋙ inclusion.op` via `minusSimplex` agrees with
horizontal composition after finite-order adjoint duality and mixed realization.

The comparisons hold as equalities of the full two-variable functors, on objects,
on arbitrary pairs of morphisms with explicit boundary transports, and in both
one-variable whiskering, postcomposition, and precomposition specializations.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

The hom-category comparisons use Fernando Chu's `IsoCat` API in Mathlib and
Tau Ceti's mixed-to-negative ordinal interpretation.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

/-- Realization carries the disjoint ordinal sum `botTopOrdinalSum ⋙ uncut` to
the full two-variable horizontal composition functor
`hom(-,+) × hom(+,-) ⥤ hom(-,-)`, reversing its factors. -/
theorem botTopOrdinalSum_comp_uncut_comp_minusSimplex :
    botTopOrdinalSum ⋙ uncut ⋙ minusSimplex =
      (botSimplex.prod topSimplex) ⋙
        CategoryTheory.Prod.swap (plus ⟶ minus) (minus ⟶ plus) ⋙
          Functor.uncurry.obj (precomposing minus plus minus) := by
  apply minusSimplexIso.symm.comp_functor_injective
  simp only [IsoCat.symm_functor, minusSimplexIso_inverse_eq_minusOrdinal]
  rw [Functor.assoc, Functor.assoc, minusSimplex_comp_minusOrdinal, Functor.comp_id,
    Functor.assoc, Functor.assoc, uncurry_precomposing_comp_minusOrdinal_mixed_eq_uncut]
  -- Unfolding Functor.prod and Prod.swap cancels the swaps and identifies the product of
  -- identity functors with the identity, leaving the two strict inverse laws below.
  exact (congrArg₂ (fun H J ↦ H.prod J ⋙ botTopOrdinalSum ⋙ uncut)
    botSimplex_comp_botOrdinal topSimplex_comp_topOrdinal).symm

/-- Realizing `uncut` of a disjoint ordinal sum gives the realized mixed paths
composed in reversed factor order. -/
-- Left non-`@[simp]` because `botTopOrdinalSum_obj`, `uncut_obj`, and
-- `minusSimplex_obj_ofCard` already rewrite the LHS.
theorem minusSimplex_obj_uncut_botTopOrdinalSum (X : BotPreserving) (Y : TopPreserving) :
    minusSimplex.obj (uncut.obj (botTopOrdinalSum.obj (X, Y))) =
      topSimplex.obj Y ≫ botSimplex.obj X :=
  Functor.congr_obj botTopOrdinalSum_comp_uncut_comp_minusSimplex (X, Y)

/-- Realizing `uncut` of a disjoint ordinal sum of maps is horizontal pasting
of the realized mixed cells in reversed factor order, with explicit boundary transports. -/
theorem minusSimplex_map_uncut_botTopOrdinalSum
    {X X' : BotPreserving} {Y Y' : TopPreserving} (α : X ⟶ X') (β : Y ⟶ Y') :
    minusSimplex.map (uncut.map (botTopOrdinalSum.map (α, β))) =
      eqToHom (minusSimplex_obj_uncut_botTopOrdinalSum X Y) ≫
        (topSimplex.map β ▷ botSimplex.obj X ≫
          topSimplex.obj Y' ◁ botSimplex.map α) ≫
            eqToHom (minusSimplex_obj_uncut_botTopOrdinalSum X' Y').symm :=
  Functor.congr_hom botTopOrdinalSum_comp_uncut_comp_minusSimplex (α ×ₘ β)

/-- Fixing the bottom-preserving ordinal in `botTopOrdinalSum ⋙ uncut` realizes
to right whiskering of the realized top-preserving cell by the realized
bottom-preserving path. -/
theorem minusSimplex_map_uncut_botTopOrdinalSum_id_left (X : BotPreserving)
    {Y Y' : TopPreserving} (β : Y ⟶ Y') :
    minusSimplex.map (uncut.map (botTopOrdinalSum.map (𝟙 X, β))) =
      eqToHom (minusSimplex_obj_uncut_botTopOrdinalSum X Y) ≫
        topSimplex.map β ▷ botSimplex.obj X ≫
          eqToHom (minusSimplex_obj_uncut_botTopOrdinalSum X Y').symm := by
  simpa only [botSimplex.map_id, Bicategory.whiskerLeft_id, Category.comp_id] using
    minusSimplex_map_uncut_botTopOrdinalSum (𝟙 X) β

/-- Fixing the top-preserving ordinal in `botTopOrdinalSum ⋙ uncut` realizes
to left whiskering of the realized bottom-preserving cell by the realized
top-preserving path. -/
theorem minusSimplex_map_uncut_botTopOrdinalSum_id_right
    {X X' : BotPreserving} (α : X ⟶ X') (Y : TopPreserving) :
    minusSimplex.map (uncut.map (botTopOrdinalSum.map (α, 𝟙 Y))) =
      eqToHom (minusSimplex_obj_uncut_botTopOrdinalSum X Y) ≫
        topSimplex.obj Y ◁ botSimplex.map α ≫
          eqToHom (minusSimplex_obj_uncut_botTopOrdinalSum X' Y).symm := by
  simpa only [topSimplex.map_id, Bicategory.id_whiskerRight, Category.id_comp] using
    minusSimplex_map_uncut_botTopOrdinalSum α (𝟙 Y)

/-- Fixing the bottom-preserving ordinal in `botTopOrdinalSum ⋙ uncut` realizes
to top-preserving realization followed by postcomposition with the realized
bottom-preserving path. -/
theorem botTopOrdinalSum_const_left_comp_uncut_comp_minusSimplex (X : BotPreserving) :
    ((Functor.const TopPreserving).obj X).prod' (𝟭 TopPreserving) ⋙
        botTopOrdinalSum ⋙ uncut ⋙ minusSimplex =
      topSimplex ⋙ postcomp minus (botSimplex.obj X) :=
  CategoryTheory.Functor.ext (fun Y ↦ minusSimplex_obj_uncut_botTopOrdinalSum X Y)
    (fun _ _ β ↦ minusSimplex_map_uncut_botTopOrdinalSum_id_left X β)

/-- Fixing the top-preserving ordinal in `botTopOrdinalSum ⋙ uncut` realizes
to bottom-preserving realization followed by precomposition with the realized
top-preserving path. -/
theorem botTopOrdinalSum_const_right_comp_uncut_comp_minusSimplex (Y : TopPreserving) :
    (𝟭 BotPreserving).prod' ((Functor.const BotPreserving).obj Y) ⋙
        botTopOrdinalSum ⋙ uncut ⋙ minusSimplex =
      botSimplex ⋙ precomp minus (topSimplex.obj Y) :=
  CategoryTheory.Functor.ext (fun X ↦ minusSimplex_obj_uncut_botTopOrdinalSum X Y)
    (fun _ _ α ↦ minusSimplex_map_uncut_botTopOrdinalSum_id_right α Y)

/-- Realizing opposite endpoint gluing via `minusSimplex` agrees with horizontal
composition `hom(-,+) × hom(+,-) ⥤ hom(-,-)` after finite-order adjoint duality
and mixed realization, in reversed factor order. -/
theorem endpointGluing_op_comp_inclusion_op_comp_minusSimplex :
    EndpointGluing.functor.op ⋙ _root_.AugmentedSimplexCategory.inclusion.op ⋙ minusSimplex =
      (prodOpEquiv TopPreserving BotPreserving).functor ⋙
        (topPreservingOpToBotPreserving ⋙ botSimplex).prod
            (botPreservingToTopPreservingOp.leftOp ⋙ topSimplex) ⋙
          CategoryTheory.Prod.swap (plus ⟶ minus) (minus ⟶ plus) ⋙
            Functor.uncurry.obj (precomposing minus plus minus) := by
  rw [← Functor.assoc, EndpointGluing.op_comp_inclusion_op]
  simp only [Functor.assoc]
  rw [botTopOrdinalSum_comp_uncut_comp_minusSimplex]
  -- `Functor.prod` distributes over functor composition definitionally.
  rfl

end TauCeti.WalkingAdjunction
