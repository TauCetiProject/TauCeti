/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Gluing
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative

/-!
# Mixed right whiskering into the negative hom-category

Appending a positive-to-negative path to a negative-to-positive cell is dual
endpoint gluing. Take the left adjoint of the cell's top-preserving ordinal
map, glue it to the fixed top ordinal obtained from the appended path's bottom
ordinal, and regard the resulting augmented map in the opposite category.
This gives the right-whiskering component of horizontal composition from the
two mixed hom-categories to the negative endomorphism category.

The comparisons hold for every mixed path and cell, including the generating
paths `f` and `g`. Object and cell formulas display the boundary transports;
the action comparison is equality of full functors.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse cell reversal, the finite-order adjoint duality, and the positive
endpoint-gluing action; no second gluing construction is needed.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite
open TauCeti.SimplexCategory
open scoped CategoryTheory.Prod

/-- Concatenating mixed paths to a negative endopath is opposite endpoint
gluing after applying the two finite-order adjoint dualities. -/
@[simp]
theorem minusOrdinal_obj_mixed_comp (p : minus ⟶ plus) (r : plus ⟶ minus) :
    minusOrdinal.obj (p ≫ r) = op (AugmentedSimplexCategory.inclusion.obj
      (EndpointGluing.functor.obj
        ((botPreservingToTopPreservingOp.obj (botOrdinal.obj r)).unop,
          topPreservingOpToBotPreserving.obj (op (topOrdinal.obj p))))) := by
  rw [minusOrdinal_obj, swapPath_comp]
  -- Exchanging the named endpoints exposes the positive mixed composite.
  erw [plusOrdinal_obj_mixed_comp, topOrdinal_obj_swapPath]
  -- Taking the left adjoint of the top ordinal recovers the bottom ordinal
  -- of the exchanged path, with the same underlying vertices.
  rfl

/-- Right whiskering a top-preserving mixed cell by a positive-to-negative
path glues its left adjoint to the fixed dual top ordinal, then takes opposites. -/
theorem minusOrdinal_map_whiskerRight_mixed {p q : minus ⟶ plus}
    (α : p ⟶ q) (r : plus ⟶ minus) :
    minusOrdinal.map (α ▷ r) =
      eqToHom (minusOrdinal_obj_mixed_comp p r) ≫
        (AugmentedSimplexCategory.inclusion.map (EndpointGluing.functor.map
          (𝟙 (botPreservingToTopPreservingOp.obj (botOrdinal.obj r)).unop,
            topPreservingOpToBotPreserving.map (topOrdinal.map α).op))).op ≫
          eqToHom (minusOrdinal_obj_mixed_comp q r).symm := by
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, eqToHom_unop, Quiver.Hom.unop_op, minusOrdinal_map]
  rw [dualCell_whiskerRight]
  -- The exchanged endpoints reduce to plus and minus before functoriality applies.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    plusOrdinal_map_whiskerRight_mixed]
  apply eq_of_heq
  -- The gluing maps agree; only their equality-transport boundaries differ.
  simp only [Category.assoc]
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff,
    heq_comp_eqToHom_iff]
  rw [topPreservingOpToBotPreserving_map_topOrdinal_map]
  exact congr_arg_heq
    (fun X : TopPreserving ↦ AugmentedSimplexCategory.inclusion.map
      (EndpointGluing.functor.map (𝟙 X ×ₘ botOrdinal.map (dualCell α))))
    (topOrdinal_obj_swapPath r)

/-- Postcomposition by a mixed path into the negative hom-category agrees
with the opposite endpoint-gluing action after finite-order adjoint duality. -/
theorem postcomp_comp_minusOrdinal_mixed (r : plus ⟶ minus) :
    postcomp minus r ⋙ minusOrdinal =
      topOrdinal ⋙ topPreservingOpToBotPreserving.rightOp ⋙
        (((Functor.const BotPreserving).obj
          (botPreservingToTopPreservingOp.obj (botOrdinal.obj r)).unop).prod' (𝟭 _) ⋙
            EndpointGluing.functor ⋙ AugmentedSimplexCategory.inclusion).op := by
  refine CategoryTheory.Functor.ext (fun p ↦ minusOrdinal_obj_mixed_comp p r) ?_
  intro p q α
  exact minusOrdinal_map_whiskerRight_mixed α r

end TauCeti.WalkingAdjunction
