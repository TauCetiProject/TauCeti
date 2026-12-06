/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Top
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex.Ordinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.TopPositive
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.IntervalTop

/-!
# Realization of horizontal composition into top-preserving walking-adjunction cells

Realizing horizontal composition into the negative-to-positive hom-category `hom(-,+)` of the
Schanuel–Street walking adjunction intertwines top-preserving ordinal sum (for positive
endomorphisms on the right) and both interval gluing and opposite bottom-preserving ordinal action
(for negative endomorphisms on the left) with horizontal composition in reversed factor order.
The comparisons hold on the full two-variable composition functors, objects, arbitrary pairs of
morphisms, and both one-variable whiskering specializations, covering empty positive and negative
endopaths as well as the one-vertex ordinal `[0]`.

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

/-! ### Positive-on-right composition via top-preserving ordinal sum -/

/-- Realization carries top-preserving ordinal sum to the full horizontal composition functor
`hom(-,+) × hom(+,+) → hom(-,+)`, reversing its factors. Empty augmented ordinals are
included. -/
theorem ordinalSum_comp_topSimplex :
    TopPreserving.ordinalSum ⋙ topSimplex =
      (plusSimplex.prod topSimplex) ⋙
        CategoryTheory.Prod.swap (plus ⟶ plus) (minus ⟶ plus) ⋙
          Functor.uncurry.obj (precomposing minus plus plus) := by
  apply topSimplexIso.symm.comp_functor_injective
  simp only [IsoCat.symm_functor, topSimplexIso_inverse_eq_topOrdinal]
  rw [Functor.assoc, topSimplex_comp_topOrdinal, Functor.comp_id,
    Functor.assoc, Functor.assoc, uncurry_precomposing_comp_topOrdinal_plus]
  exact (congrArg₂ (fun H J ↦ H.prod J ⋙ TopPreserving.ordinalSum)
    plusSimplex_comp_plusOrdinal topSimplex_comp_topOrdinal).symm

/-- Realizing a top-preserving ordinal sum gives the realized mixed path followed by the
realized positive path. -/
@[simp]
theorem topSimplex_obj_ordinalSum (R : AugmentedSimplexCategory) (X : TopPreserving) :
    topSimplex.obj (TopPreserving.ordinalSum.obj (R, X)) =
      topSimplex.obj X ≫ plusSimplex.obj R :=
  Functor.congr_obj ordinalSum_comp_topSimplex (R, X)

/-- Realizing a top-preserving ordinal sum of maps is horizontal pasting of the realized
cells in reversed factor order, with explicit boundary transports. -/
@[simp]
theorem topSimplex_map_ordinalSum {R S : AugmentedSimplexCategory} {X Y : TopPreserving}
    (α : R ⟶ S) (β : X ⟶ Y) :
    topSimplex.map (TopPreserving.ordinalSum.map (α ×ₘ β)) =
      eqToHom (topSimplex_obj_ordinalSum R X) ≫
        (topSimplex.map β ▷ plusSimplex.obj R ≫
          topSimplex.obj Y ◁ plusSimplex.map α) ≫
            eqToHom (topSimplex_obj_ordinalSum S Y).symm :=
  Functor.congr_hom ordinalSum_comp_topSimplex (α ×ₘ β)

/-- Realizing top-preserving ordinal sum with a fixed augmented ordinal on the left is right
whiskering of the realized mixed cell by the realized positive path. -/
theorem topSimplex_map_ordinalSum_id_left (R : AugmentedSimplexCategory)
    {X Y : TopPreserving} (β : X ⟶ Y) :
    topSimplex.map (TopPreserving.ordinalSum.map (𝟙 R ×ₘ β)) =
      eqToHom (topSimplex_obj_ordinalSum R X) ≫
        topSimplex.map β ▷ plusSimplex.obj R ≫
          eqToHom (topSimplex_obj_ordinalSum R Y).symm := by
  simpa only [plusSimplex.map_id, Bicategory.whiskerLeft_id, Category.comp_id] using
    topSimplex_map_ordinalSum (𝟙 R) β

/-- Realizing top-preserving ordinal sum with a fixed top-preserving ordinal on the right is
left whiskering of the realized positive cell by the realized mixed path. -/
theorem topSimplex_map_ordinalSum_id_right {R S : AugmentedSimplexCategory}
    (α : R ⟶ S) (X : TopPreserving) :
    topSimplex.map (TopPreserving.ordinalSum.map (α ×ₘ 𝟙 X)) =
      eqToHom (topSimplex_obj_ordinalSum R X) ≫
        topSimplex.obj X ◁ plusSimplex.map α ≫
          eqToHom (topSimplex_obj_ordinalSum S X).symm := by
  simpa only [topSimplex.map_id, Bicategory.id_whiskerRight, Category.id_comp] using
    topSimplex_map_ordinalSum α (𝟙 X)

/-- Fixing the augmented ordinal on the left in top-preserving ordinal sum realizes to
postcomposition by the realized positive path. -/
theorem ordinalSum_const_left_comp_topSimplex (R : AugmentedSimplexCategory) :
    ((Functor.const TopPreserving).obj R).prod' (𝟭 TopPreserving) ⋙
        TopPreserving.ordinalSum ⋙ topSimplex =
      topSimplex ⋙ postcomp minus (plusSimplex.obj R) :=
  CategoryTheory.Functor.ext (fun X ↦ topSimplex_obj_ordinalSum R X)
    (fun _ _ β ↦ topSimplex_map_ordinalSum_id_left R β)

/-- Fixing the top-preserving ordinal on the right in top-preserving ordinal sum realizes to
precomposition by the realized mixed path. -/
theorem ordinalSum_const_right_comp_topSimplex (X : TopPreserving) :
    (𝟭 AugmentedSimplexCategory).prod' ((Functor.const AugmentedSimplexCategory).obj X) ⋙
        TopPreserving.ordinalSum ⋙ topSimplex =
      plusSimplex ⋙ precomp plus (topSimplex.obj X) :=
  CategoryTheory.Functor.ext (fun R ↦ topSimplex_obj_ordinalSum R X)
    (fun _ _ α ↦ topSimplex_map_ordinalSum_id_right α X)

/-! ### Negative-on-left composition via interval gluing -/

/-- Realization carries top-interval gluing to the full horizontal composition functor
`hom(-,-) × hom(-,+) → hom(-,+)`, reversing its factors and converting intervals via `uncut`. -/
theorem topInterval_comp_topSimplex :
    EndpointGluing.topInterval ⋙ topSimplex =
      (topSimplex.prod (uncut ⋙ minusSimplex)) ⋙
        CategoryTheory.Prod.swap (minus ⟶ plus) (minus ⟶ minus) ⋙
          Functor.uncurry.obj (precomposing minus minus plus) := by
  apply topSimplexIso.symm.comp_functor_injective
  simp only [IsoCat.symm_functor, topSimplexIso_inverse_eq_topOrdinal]
  rw [Functor.assoc, topSimplex_comp_topOrdinal, Functor.comp_id,
    Functor.assoc, Functor.assoc, uncurry_precomposing_comp_topOrdinal_eq_topInterval]
  have hcut : (uncut ⋙ minusSimplex) ⋙ (minusOrdinal ⋙ cut) = 𝟭 EndpointPreserving := by
    rw [Functor.assoc, ← Functor.assoc minusSimplex, minusSimplex_comp_minusOrdinal,
      Functor.id_comp, uncut_comp_cut]
  exact (congrArg₂ (fun H J ↦ H.prod J ⋙ EndpointGluing.topInterval)
    topSimplex_comp_topOrdinal hcut).symm

/-- Realizing top-interval gluing gives the negative realization of the uncut interval
composed with the realized mixed path. -/
theorem topSimplex_obj_topInterval (X : TopPreserving) (I : EndpointPreserving) :
    topSimplex.obj (EndpointGluing.topInterval.obj (X, I)) =
      minusSimplex.obj (uncut.obj I) ≫ topSimplex.obj X :=
  Functor.congr_obj topInterval_comp_topSimplex (X, I)

/-- Realizing a top-interval gluing of maps is horizontal pasting of the uncut negative cell
and the realized mixed cell in reversed order, with explicit boundary transports. -/
@[simp]
theorem topSimplex_map_topInterval {X Y : TopPreserving} {I J : EndpointPreserving}
    (α : X ⟶ Y) (β : I ⟶ J) :
    topSimplex.map (EndpointGluing.topInterval.map (α ×ₘ β)) =
      eqToHom (topSimplex_obj_topInterval X I) ≫
        (minusSimplex.map (uncut.map β) ▷ topSimplex.obj X ≫
          minusSimplex.obj (uncut.obj J) ◁ topSimplex.map α) ≫
            eqToHom (topSimplex_obj_topInterval Y J).symm :=
  Functor.congr_hom topInterval_comp_topSimplex (α ×ₘ β)

/-- Realizing top-interval gluing with a fixed top-preserving ordinal on the left is right
whiskering of the uncut negative cell by the realized mixed path. -/
theorem topSimplex_map_topInterval_id_left (X : TopPreserving)
    {I J : EndpointPreserving} (β : I ⟶ J) :
    topSimplex.map (EndpointGluing.topInterval.map (𝟙 X ×ₘ β)) =
      eqToHom (topSimplex_obj_topInterval X I) ≫
        minusSimplex.map (uncut.map β) ▷ topSimplex.obj X ≫
          eqToHom (topSimplex_obj_topInterval X J).symm := by
  simpa only [topSimplex.map_id, Bicategory.whiskerLeft_id, Category.comp_id] using
    topSimplex_map_topInterval (𝟙 X) β

/-- Realizing top-interval gluing with a fixed endpoint-preserving interval on the right is
left whiskering of the realized mixed cell by the realized uncut negative path. -/
theorem topSimplex_map_topInterval_id_right {X Y : TopPreserving}
    (α : X ⟶ Y) (I : EndpointPreserving) :
    topSimplex.map (EndpointGluing.topInterval.map (α ×ₘ 𝟙 I)) =
      eqToHom (topSimplex_obj_topInterval X I) ≫
        minusSimplex.obj (uncut.obj I) ◁ topSimplex.map α ≫
          eqToHom (topSimplex_obj_topInterval Y I).symm := by
  simpa only [uncut.map_id, minusSimplex.map_id, Bicategory.id_whiskerRight,
    Category.id_comp] using topSimplex_map_topInterval α (𝟙 I)

/-- Fixing the top-preserving ordinal in top-interval gluing realizes to uncut negative
realization followed by postcomposition with the realized mixed path. -/
theorem topInterval_const_left_comp_topSimplex (X : TopPreserving) :
    ((Functor.const EndpointPreserving).obj X).prod' (𝟭 EndpointPreserving) ⋙
        EndpointGluing.topInterval ⋙ topSimplex =
      (uncut ⋙ minusSimplex) ⋙ postcomp minus (topSimplex.obj X) :=
  CategoryTheory.Functor.ext (fun I ↦ topSimplex_obj_topInterval X I)
    (fun _ _ β ↦ topSimplex_map_topInterval_id_left X β)

/-- Fixing the interval in top-interval gluing realizes to precomposition by the realized
uncut negative path. -/
theorem topInterval_const_right_comp_topSimplex (I : EndpointPreserving) :
    (𝟭 TopPreserving).prod' ((Functor.const TopPreserving).obj I) ⋙
        EndpointGluing.topInterval ⋙ topSimplex =
      topSimplex ⋙ precomp plus (minusSimplex.obj (uncut.obj I)) :=
  CategoryTheory.Functor.ext (fun X ↦ topSimplex_obj_topInterval X I)
    (fun _ _ α ↦ topSimplex_map_topInterval_id_right α I)

/-! ### Negative-on-left composition via opposite bottom-preserving ordinal action -/

/-- Realization carries the dualized opposite bottom-preserving ordinal action to the full
horizontal composition functor `hom(-,-) × hom(-,+) → hom(-,+)`, reversing its factors. -/
theorem ordinalSum_op_comp_topSimplex :
    (topPreservingOpToBotPreserving.rightOp.prod (𝟭 AugmentedSimplexCategoryᵒᵖ) ⋙
      (prodOpEquiv BotPreserving AugmentedSimplexCategory).inverse ⋙
        BotPreserving.ordinalSum.op ⋙ botPreservingToTopPreservingOp.leftOp) ⋙ topSimplex =
      (topSimplex.prod minusSimplex) ⋙
        CategoryTheory.Prod.swap (minus ⟶ plus) (minus ⟶ minus) ⋙
          Functor.uncurry.obj (precomposing minus minus plus) := by
  apply topSimplexIso.symm.comp_functor_injective
  simp only [IsoCat.symm_functor, topSimplexIso_inverse_eq_topOrdinal]
  rw [Functor.assoc, topSimplex_comp_topOrdinal, Functor.comp_id,
    Functor.assoc, Functor.assoc, uncurry_precomposing_comp_topOrdinal]
  exact (congrArg₂ (fun H J ↦ H.prod J ⋙
    (topPreservingOpToBotPreserving.rightOp.prod (𝟭 AugmentedSimplexCategoryᵒᵖ) ⋙
      (prodOpEquiv BotPreserving AugmentedSimplexCategory).inverse ⋙
        BotPreserving.ordinalSum.op ⋙ botPreservingToTopPreservingOp.leftOp))
    topSimplex_comp_topOrdinal minusSimplex_comp_minusOrdinal).symm

/-- Realizing the dualized opposite bottom-preserving ordinal sum gives the realized negative
path followed by the realized mixed path. -/
theorem topSimplex_obj_botOrdinalSum_op (X : TopPreserving) (R : AugmentedSimplexCategoryᵒᵖ) :
    topSimplex.obj (botPreservingToTopPreservingOp.obj
      (BotPreserving.ordinalSum.obj (topPreservingOpToBotPreserving.obj (op X), R.unop))).unop =
      minusSimplex.obj R ≫ topSimplex.obj X :=
  Functor.congr_obj ordinalSum_op_comp_topSimplex (X, R)

/-- Realizing a dualized opposite bottom-preserving ordinal sum of maps is horizontal pasting
of the realized negative and mixed cells in reversed order, with explicit boundary transports. -/
@[simp]
theorem topSimplex_map_botOrdinalSum_op {X Y : TopPreserving} {R S : AugmentedSimplexCategoryᵒᵖ}
    (α : X ⟶ Y) (β : R ⟶ S) :
    topSimplex.map (botPreservingToTopPreservingOp.map
      (BotPreserving.ordinalSum.map (topPreservingOpToBotPreserving.map α.op ×ₘ β.unop))).unop =
      eqToHom (topSimplex_obj_botOrdinalSum_op X R) ≫
        (minusSimplex.map β ▷ topSimplex.obj X ≫
          minusSimplex.obj S ◁ topSimplex.map α) ≫
            eqToHom (topSimplex_obj_botOrdinalSum_op Y S).symm :=
  Functor.congr_hom ordinalSum_op_comp_topSimplex (α ×ₘ β)

/-- Realizing the dualized opposite bottom-preserving ordinal sum with a fixed top-preserving
ordinal is right whiskering of the realized negative cell by the realized mixed path. -/
theorem topSimplex_map_botOrdinalSum_op_id_left (X : TopPreserving)
    {R S : AugmentedSimplexCategoryᵒᵖ} (β : R ⟶ S) :
    topSimplex.map (botPreservingToTopPreservingOp.map
      (BotPreserving.ordinalSum.map
        (𝟙 (topPreservingOpToBotPreserving.obj (op X)) ×ₘ β.unop))).unop =
      eqToHom (topSimplex_obj_botOrdinalSum_op X R) ≫
        minusSimplex.map β ▷ topSimplex.obj X ≫
          eqToHom (topSimplex_obj_botOrdinalSum_op X S).symm := by
  simpa only [op_id, topPreservingOpToBotPreserving.map_id, topSimplex.map_id,
    Bicategory.whiskerLeft_id, Category.comp_id] using
    topSimplex_map_botOrdinalSum_op (𝟙 X) β

/-- Realizing the dualized opposite bottom-preserving ordinal sum with a fixed opposite
augmented ordinal is left whiskering of the realized mixed cell by the realized negative path. -/
theorem topSimplex_map_botOrdinalSum_op_id_right {X Y : TopPreserving}
    (α : X ⟶ Y) (R : AugmentedSimplexCategoryᵒᵖ) :
    topSimplex.map (botPreservingToTopPreservingOp.map
      (BotPreserving.ordinalSum.map
        (topPreservingOpToBotPreserving.map α.op ×ₘ 𝟙 R.unop))).unop =
      eqToHom (topSimplex_obj_botOrdinalSum_op X R) ≫
        minusSimplex.obj R ◁ topSimplex.map α ≫
          eqToHom (topSimplex_obj_botOrdinalSum_op Y R).symm := by
  simpa only [unop_id, minusSimplex.map_id, Bicategory.id_whiskerRight,
    Category.id_comp] using topSimplex_map_botOrdinalSum_op α (𝟙 R)

end TauCeti.WalkingAdjunction
