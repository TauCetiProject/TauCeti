/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.Negative
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal

/-!
# Mixed left whiskering into negative ordinals

Prepending a path from `minus` to `plus` to a cell from `plus` to `minus`
takes the right adjoint of its bottom-preserving ordinal map, forgets endpoint
preservation, and appends a fixed ordinal block. The block has one fewer vertex
than the top-preserving ordinal of the prepended path. This describes the left
factor of mixed-to-negative horizontal composition on arbitrary cells.

The comparison is an equality of functors. In particular it includes the path
`g`, for which the fixed block is empty, and the boundary transports for every
mixed source and target path.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse cell reversal, finite-order adjoint duality, and Robin Carlier's ordinal
sum in Mathlib.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory MonoidalCategory Opposite
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory

private theorem precomp_g_dual :
    precomp minus g ⋙ minusOrdinal =
      dualHom plus minus ⋙ (precomp plus f ⋙ plusOrdinal).op := by
  refine CategoryTheory.Functor.ext (fun p ↦ congrArg op
    (congrArg plusOrdinal.obj ((swapPath_comp g p).trans
      (congrArg (· ≫ swapPath p) swapPath_g)))) ?_
  intro p q α
  apply Quiver.Hom.unop_inj
  -- Named endpoints require extended rewriting to expose opposite transports.
  erw [unop_comp, unop_comp, eqToHom_unop, eqToHom_unop]
  apply eq_of_heq
  erw [heq_comp_eqToHom_iff, heq_eqToHom_comp_iff]
  -- The precomposition, opposite, and reversal wrappers compute to these cell maps.
  change plusOrdinal.map (dualCell (g ◁ α)) ≍ plusOrdinal.map (f ◁ dualCell α)
  rw [dualCell_whiskerLeft]
  -- Normalize the exchanged endpoints in the boundary transports.
  dsimp only [swap]
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  erw [swapPath_g]

/-- Prepending the generating right adjoint takes the finite-order right adjoint
of the bottom-preserving map and forgets preservation of its greatest vertex. -/
theorem precomp_g_comp_minusOrdinal :
    precomp minus g ⋙ minusOrdinal =
      botOrdinal ⋙ botPreservingToTopPreservingOp ⋙
        (wideSubcategoryInclusion preservesTop ⋙
          _root_.AugmentedSimplexCategory.inclusion).op := by
  rw [precomp_g_dual, precomp_f_comp_plusOrdinal]
  apply (homDuality plus minus).symm.functor_comp_injective
  rw [IsoCat.symm_functor, homDuality_inverse]
  -- Exchanging the named endpoints aligns the hom-category instances for reassociation.
  erw [← Functor.assoc, dualHomInverse_comp_dualHom, Functor.id_comp]
  rw [dualHomInverse_plus_minus]
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) ?_
  intro p q α
  -- Both sides reverse the cell, take its finite-order right adjoint, and forget endpoints.
  exact HEq.rfl

/-- Left whiskering by any negative-to-positive path takes right adjoints of
bottom-preserving maps and appends a fixed block in the opposite augmented
simplex category. The block is empty precisely for the generating path `g`. -/
theorem precomp_comp_minusOrdinal_mixed (r : minus ⟶ plus) :
    precomp minus r ⋙ minusOrdinal =
      botOrdinal ⋙ botPreservingToTopPreservingOp ⋙
        (wideSubcategoryInclusion preservesTop ⋙
          _root_.AugmentedSimplexCategory.inclusion).op ⋙
            tensorRight (op (ofCard (topOrdinal.obj r).obj.len)) := by
  have hneg (s : minus ⟶ minus) : precomp minus s ⋙ minusOrdinal =
      minusOrdinal ⋙ tensorRight (minusOrdinal.obj s) :=
    CategoryTheory.Functor.ext (fun p ↦ minusOrdinal_obj_comp s p)
      (fun _ _ α ↦ minusOrdinal_map_whiskerLeft s α)
  have hcomp (s : minus ⟶ minus) :
      precomp minus (s ≫ g) = precomp minus g ⋙ precomp minus s := by
    -- The path associator is the equality transport for strict associativity.
    exact CategoryTheory.Functor.ext_of_iso (associatorNatIsoRight s g minus)
      (fun p ↦ Strict.assoc s g p) (fun p ↦ by simp only [associatorNatIsoRight_hom_app,
        Strict.associator_eqToIso, eqToIso.hom]; rfl)
  have hr := loopPow_comp_g_topOrdinal_obj r
  conv_lhs => rw [← hr]
  rw [hcomp, Functor.assoc, hneg,
    ← Functor.assoc, precomp_g_comp_minusOrdinal, minusOrdinal_obj_loopPow]
  rfl

/-- Left whiskering a positive-to-negative cell by a negative-to-positive path
applies its finite-order right adjoint to the first block and fixes the second.
All source and target paths are arbitrary, including the generating paths. -/
theorem minusOrdinal_map_whiskerLeft_mixed (r : minus ⟶ plus)
    {p q : plus ⟶ minus} (α : p ⟶ q) :
    minusOrdinal.map (r ◁ α) =
      eqToHom (Functor.congr_obj (precomp_comp_minusOrdinal_mixed r) p) ≫
        MonoidalCategory.whiskerRight
          (_root_.AugmentedSimplexCategory.inclusion.map
            (botPreservingToTopPreservingOp.map (botOrdinal.map α)).unop.hom).op
          (op (ofCard (topOrdinal.obj r).obj.len)) ≫
            eqToHom (Functor.congr_obj (precomp_comp_minusOrdinal_mixed r) q).symm :=
  Functor.congr_hom (precomp_comp_minusOrdinal_mixed r) α

end TauCeti.WalkingAdjunction
