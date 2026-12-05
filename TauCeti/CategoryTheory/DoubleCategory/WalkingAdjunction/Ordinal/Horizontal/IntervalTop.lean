/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.Top
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing.Duality

/-!
# Negative-to-positive horizontal composition via interval gluing

Composition of a negative endopath with a negative-to-positive path in the
walking adjunction corresponds directly to gluing the cut interval of the
negative endopath onto the right of the top-preserving ordinal of the mixed
path. Diagrammatic composition reverses the order of the two factors in
`EndpointGluing.topInterval`.

The comparisons hold for arbitrary cells and empty negative endopaths, giving
the full two-variable functor identity together with both whiskering formulas
and the postcomposition and precomposition specializations.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the opposite-ordinal composition comparison and the duality between
bottom-preserving ordinal sum and interval gluing.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

/-- Concatenating a negative endopath with a negative-to-positive path glues the
cut interval of the negative path onto the right of the top-preserving ordinal. -/
theorem topOrdinal_obj_comp_interval (p : minus ⟶ minus) (r : minus ⟶ plus) :
    topOrdinal.obj (p ≫ r) =
      EndpointGluing.topInterval.obj (topOrdinal.obj r, cut.obj (minusOrdinal.obj p)) := by
  refine (topOrdinal_obj_comp p r).trans ?_
  have h := EndpointGluing.botPreservingToTopPreservingOp_ordinalSum_obj
    (topPreservingOpToBotPreserving.obj (op (topOrdinal.obj r))) (minusOrdinal.obj p).unop
  have hr : (botPreservingToTopPreservingOp.obj
      (topPreservingOpToBotPreserving.obj (op (topOrdinal.obj r)))).unop = topOrdinal.obj r := by
    cases topOrdinal.obj r
    rfl
  rw [hr, op_unop] at h
  exact h

/-- The full two-variable horizontal composition functor into `hom(-,+)` agrees
with `EndpointGluing.topInterval` on the top-preserving ordinal and cut interval,
in reversed factor order. -/
theorem uncurry_precomposing_comp_topOrdinal_interval :
    Functor.uncurry.obj (precomposing minus minus plus) ⋙ topOrdinal =
      (minusOrdinal ⋙ cut).prod topOrdinal ⋙
        CategoryTheory.Prod.swap _ _ ⋙ EndpointGluing.topInterval := by
  rw [uncurry_precomposing_comp_topOrdinal]
  have hassoc :
      minusOrdinal.prod topOrdinal ⋙ CategoryTheory.Prod.swap _ _ ⋙
          topPreservingOpToBotPreserving.rightOp.prod (𝟭 AugmentedSimplexCategoryᵒᵖ) ⋙
            (prodOpEquiv BotPreserving AugmentedSimplexCategory).inverse ⋙
              BotPreserving.ordinalSum.op ⋙ botPreservingToTopPreservingOp.leftOp =
        minusOrdinal.prod topOrdinal ⋙ CategoryTheory.Prod.swap _ _ ⋙
          (topPreservingOpToBotPreserving.rightOp.prod (𝟭 AugmentedSimplexCategoryᵒᵖ) ⋙
            (prodOpEquiv BotPreserving AugmentedSimplexCategory).inverse ⋙
              BotPreserving.ordinalSum.op ⋙ botPreservingToTopPreservingOp.leftOp) := rfl
  rw [hassoc, EndpointGluing.ordinalSum_op_comp_botPreservingToTopPreservingOp]
  rfl

/-- Horizontal pasting of a negative endocell and a negative-to-positive cell
acts by `EndpointGluing.topInterval` in reversed factor order. -/
theorem topOrdinal_map_whiskerRight_comp_whiskerLeft_interval
    {p q : minus ⟶ minus} {r s : minus ⟶ plus} (α : p ⟶ q) (β : r ⟶ s) :
    topOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (topOrdinal_obj_comp_interval p r) ≫
        EndpointGluing.topInterval.map (topOrdinal.map β, cut.map (minusOrdinal.map α)) ≫
          eqToHom (topOrdinal_obj_comp_interval q s).symm :=
  Functor.congr_hom uncurry_precomposing_comp_topOrdinal_interval (X := (p, r)) (Y := (q, s))
    (α, β)

/-- Right whiskering a negative endocell by a negative-to-positive path acts on
the cut-interval factor of `EndpointGluing.topInterval`. -/
theorem topOrdinal_map_whiskerRight_interval {p q : minus ⟶ minus}
    (α : p ⟶ q) (r : minus ⟶ plus) :
    topOrdinal.map (α ▷ r) =
      eqToHom (topOrdinal_obj_comp_interval p r) ≫
        EndpointGluing.topInterval.map (𝟙 (topOrdinal.obj r), cut.map (minusOrdinal.map α)) ≫
          eqToHom (topOrdinal_obj_comp_interval q r).symm := by
  have h := topOrdinal_map_whiskerRight_comp_whiskerLeft_interval α (𝟙 r)
  simp only [whiskerLeft_id, Category.comp_id, topOrdinal.map_id] at h
  exact h

/-- Left whiskering a negative-to-positive cell by a negative endopath acts on
the top-preserving factor and fixes the cut-interval factor. -/
theorem topOrdinal_map_whiskerLeft_interval (r : minus ⟶ minus)
    {p q : minus ⟶ plus} (α : p ⟶ q) :
    topOrdinal.map (r ◁ α) =
      eqToHom (topOrdinal_obj_comp_interval r p) ≫
        EndpointGluing.topInterval.map (topOrdinal.map α, 𝟙 (cut.obj (minusOrdinal.obj r))) ≫
          eqToHom (topOrdinal_obj_comp_interval r q).symm := by
  have h := topOrdinal_map_whiskerRight_comp_whiskerLeft_interval (𝟙 r) α
  simp only [id_whiskerRight, Category.id_comp, minusOrdinal.map_id, cut.map_id] at h
  exact h

/-- Postcomposition by a negative-to-positive path agrees with gluing the cut
interval of the negative endopath onto the fixed top-preserving ordinal. -/
theorem postcomp_comp_topOrdinal_interval (r : minus ⟶ plus) :
    postcomp minus r ⋙ topOrdinal =
      ((Functor.const (minus ⟶ minus)).obj (topOrdinal.obj r)).prod' (minusOrdinal ⋙ cut) ⋙
        EndpointGluing.topInterval := by
  refine CategoryTheory.Functor.ext (fun p ↦ topOrdinal_obj_comp_interval p r) ?_
  intro p q α
  exact topOrdinal_map_whiskerRight_interval α r

/-- Precomposition by a negative endopath agrees with gluing its fixed cut
interval onto the right of the top-preserving ordinal. -/
theorem precomp_comp_topOrdinal_interval (p : minus ⟶ minus) :
    precomp plus p ⋙ topOrdinal =
      topOrdinal.prod'
          ((Functor.const (minus ⟶ plus)).obj (cut.obj (minusOrdinal.obj p))) ⋙
        EndpointGluing.topInterval := by
  refine CategoryTheory.Functor.ext (fun r ↦ topOrdinal_obj_comp_interval p r) ?_
  intro r s α
  exact topOrdinal_map_whiskerLeft_interval p α

end TauCeti.WalkingAdjunction
