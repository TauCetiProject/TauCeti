/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Top
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.Gluing

/-!
# Realization of endpoint gluing into positive walking-adjunction cells

Realizing endpoint gluing `EndpointGluing.functor ⋙ AugmentedSimplexCategory.inclusion`
via `plusSimplex` agrees with horizontal composition `hom(+,-) × hom(-,+) ⥤ hom(+,+)` in the
Schanuel–Street walking adjunction, reversing the diagrammatic order of the two mixed factors.
This gives the realization-direction counterpart of the finite-ordinal interpretation
`uncurry_precomposing_comp_plusOrdinal_mixed`.

The comparisons hold as an equality of the full two-variable functors, on objects, on arbitrary
pairs of morphisms with explicit boundary transports, and in both one-variable whiskering,
postcomposition, and precomposition specializations, including the one-vertex ordinals `[0]`
realizing to the generating left and right adjoints `f` and `g`.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Fernando Chu's `IsoCat` cancellation API in Mathlib together with Tau Ceti's
mixed-to-positive ordinal interpretation and strict inverse hom-category isomorphisms.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Simplicial
open TauCeti.SimplexCategory
open scoped CategoryTheory.Prod

/-- Realization carries endpoint gluing to the full horizontal composition functor
`hom(+,-) × hom(-,+) → hom(+,+)`, reversing its factors. -/
theorem endpointGluing_comp_plusSimplex :
    EndpointGluing.functor ⋙ _root_.AugmentedSimplexCategory.inclusion ⋙ plusSimplex =
      (topSimplex.prod botSimplex) ⋙
        CategoryTheory.Prod.swap (minus ⟶ plus) (plus ⟶ minus) ⋙
          Functor.uncurry.obj (precomposing plus minus plus) := by
  apply plusSimplexIso.symm.comp_functor_injective
  simp only [IsoCat.symm_functor, plusSimplexIso_inverse_eq_plusOrdinal]
  rw [Functor.assoc, Functor.assoc, plusSimplex_comp_plusOrdinal, Functor.comp_id,
    Functor.assoc, Functor.assoc, uncurry_precomposing_comp_plusOrdinal_mixed]
  -- The two swaps cancel, leaving the product of the two strict inverse laws.
  exact (congrArg₂ (fun H J ↦ H.prod J ⋙ EndpointGluing.functor ⋙
      _root_.AugmentedSimplexCategory.inclusion)
    topSimplex_comp_topOrdinal botSimplex_comp_botOrdinal).symm

/-- Realizing the endpoint gluing of a top-preserving ordinal and a bottom-preserving
ordinal gives their realized mixed paths composed in reversed order. -/
-- Left non-`@[simp]` because `EndpointGluing.functor_obj` already rewrites the LHS.
theorem plusSimplex_obj_endpointGluing (X : TopPreserving) (Y : BotPreserving) :
    plusSimplex.obj (_root_.AugmentedSimplexCategory.inclusion.obj
      (EndpointGluing.functor.obj (X, Y))) =
      botSimplex.obj Y ≫ topSimplex.obj X :=
  Functor.congr_obj endpointGluing_comp_plusSimplex (X, Y)

/-- Realizing an endpoint gluing of maps is horizontal pasting of the realized mixed
cells in reversed factor order, with explicit boundary transports. -/
@[simp]
theorem plusSimplex_map_endpointGluing {X X' : TopPreserving} {Y Y' : BotPreserving}
    (α : X ⟶ X') (β : Y ⟶ Y') :
    plusSimplex.map (X := .of ⦋X.obj.len + Y.obj.len⦌) (Y := .of ⦋X'.obj.len + Y'.obj.len⦌)
      (EndpointGluing.map α β) =
      eqToHom (plusSimplex_obj_endpointGluing X Y) ≫
        (botSimplex.map β ▷ topSimplex.obj X ≫
          botSimplex.obj Y' ◁ topSimplex.map α) ≫
            eqToHom (plusSimplex_obj_endpointGluing X' Y').symm :=
  Functor.congr_hom endpointGluing_comp_plusSimplex (α ×ₘ β)

/-- Realizing endpoint gluing with a fixed top-preserving ordinal on the left is right
whiskering of the realized bottom-preserving cell by the realized top-preserving path. -/
theorem plusSimplex_map_endpointGluing_id_left (X : TopPreserving)
    {Y Y' : BotPreserving} (β : Y ⟶ Y') :
    plusSimplex.map (X := .of ⦋X.obj.len + Y.obj.len⦌) (Y := .of ⦋X.obj.len + Y'.obj.len⦌)
      (EndpointGluing.map (𝟙 X) β) =
      eqToHom (plusSimplex_obj_endpointGluing X Y) ≫
        botSimplex.map β ▷ topSimplex.obj X ≫
          eqToHom (plusSimplex_obj_endpointGluing X Y').symm := by
  simpa only [topSimplex.map_id, Bicategory.whiskerLeft_id, Category.comp_id] using
    plusSimplex_map_endpointGluing (𝟙 X) β

/-- Realizing endpoint gluing with a fixed bottom-preserving ordinal on the right is left
whiskering of the realized top-preserving cell by the realized bottom-preserving path. -/
theorem plusSimplex_map_endpointGluing_id_right {X X' : TopPreserving}
    (α : X ⟶ X') (Y : BotPreserving) :
    plusSimplex.map (X := .of ⦋X.obj.len + Y.obj.len⦌) (Y := .of ⦋X'.obj.len + Y.obj.len⦌)
      (EndpointGluing.map α (𝟙 Y)) =
      eqToHom (plusSimplex_obj_endpointGluing X Y) ≫
        botSimplex.obj Y ◁ topSimplex.map α ≫
          eqToHom (plusSimplex_obj_endpointGluing X' Y).symm := by
  simpa only [botSimplex.map_id, Bicategory.id_whiskerRight, Category.id_comp] using
    plusSimplex_map_endpointGluing α (𝟙 Y)

/-- Fixing the top-preserving ordinal in endpoint gluing realizes to bottom-preserving
realization followed by postcomposition with the realized top-preserving path. -/
theorem endpointGluing_const_left_comp_plusSimplex (X : TopPreserving) :
    ((Functor.const BotPreserving).obj X).prod' (𝟭 BotPreserving) ⋙
        EndpointGluing.functor ⋙ _root_.AugmentedSimplexCategory.inclusion ⋙ plusSimplex =
      botSimplex ⋙ postcomp plus (topSimplex.obj X) :=
  CategoryTheory.Functor.ext (fun Y ↦ plusSimplex_obj_endpointGluing X Y)
    (fun _ _ β ↦ plusSimplex_map_endpointGluing_id_left X β)

/-- Fixing the bottom-preserving ordinal in endpoint gluing realizes to top-preserving
realization followed by precomposition with the realized bottom-preserving path. -/
theorem endpointGluing_const_right_comp_plusSimplex (Y : BotPreserving) :
    (𝟭 TopPreserving).prod' ((Functor.const TopPreserving).obj Y) ⋙
        EndpointGluing.functor ⋙ _root_.AugmentedSimplexCategory.inclusion ⋙ plusSimplex =
      topSimplex ⋙ precomp plus (botSimplex.obj Y) :=
  CategoryTheory.Functor.ext (fun X ↦ plusSimplex_obj_endpointGluing X Y)
    (fun _ _ α ↦ plusSimplex_map_endpointGluing_id_right α Y)

end TauCeti.WalkingAdjunction
