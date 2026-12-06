/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Whiskering
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Left whiskering under negative simplex realization

Right ordinal sum in the opposite augmented simplex category realizes to left
whiskering in the negative hom-category of the walking adjunction. The comparison
is an equality of functors, with a cell formula displaying its boundary transports.
Empty ordinals and empty negative paths are included.

The opposite category reverses cells without reversing vertices or paths.
The ordinal-sum factors are reversed because paths compose in diagrammatic order.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse cell reversal and positive simplex realization, Mathlib's opposite monoidal
structure, and Robin Carlier's ordinal-sum tensor product.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Opposite Simplicial

/-- Negative realization turns ordinal sum into path composition with reversed factors. -/
@[simp]
theorem minusSimplex_obj_tensor (X Y : AugmentedSimplexCategoryᵒᵖ) :
    minusSimplex.obj (X ⊗ Y) = minusSimplex.obj Y ≫ minusSimplex.obj X := by
  simp only [minusSimplex_obj, unop_tensorObj, plusSimplex_obj_tensor, swapPath_comp]
  -- The exchanged plus endpoint computes to minus in the path category.
  rfl

/-- Right whiskering an opposite ordinal map realizes to left whiskering its
negative cell, with explicit boundary transports. Empty ordinals are allowed. -/
theorem minusSimplex_map_whiskerRight {X Y : AugmentedSimplexCategoryᵒᵖ}
    (α : X ⟶ Y) (R : AugmentedSimplexCategoryᵒᵖ) :
    minusSimplex.map (α ▷ R) = eqToHom (minusSimplex_obj_tensor X R) ≫
      minusSimplex.obj R ◁ minusSimplex.map α ≫
        eqToHom (minusSimplex_obj_tensor Y R).symm := by
  have hd := congrArg (fun β ↦ ((dualHom plus plus).map β).unop)
    (plusSimplex_map_whiskerRight α.unop R.unop)
  simp only [Functor.map_comp, eqToHom_map, unop_comp, eqToHom_unop] at hd
  simp only [dualHom_map, Quiver.Hom.unop_op, unop_comp, eqToHom_unop] at hd
  have hd' := heq_of_eq hd
  simp only [Category.assoc, eqToHom_trans, eqToHom_comp_heq_iff,
    comp_eqToHom_heq_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at hd'
  rw [minusSimplex_map, unop_whiskerRight]
  apply eq_of_heq
  -- Reduce the exchanged endpoint wrappers to remove the boundary transports.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine hd'.trans ?_
  rw [dualCell_whiskerLeft, minusSimplex_map]
  -- The named endpoints hide the bicategory instance needed by the whiskering rules.
  erw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp,
    Bicategory.whiskerLeft_eqToHom, Bicategory.whiskerLeft_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact (congr_arg_heq (fun p : minus ⟶ minus ↦ p ◁ dualCell (plusSimplex.map α.unop))
    (minusSimplex_obj R)).symm

/-- Negative realization identifies right ordinal sum with precomposition by
the realized path, as an equality of full functors. -/
theorem tensorRight_comp_minusSimplex (R : AugmentedSimplexCategoryᵒᵖ) :
    tensorRight R ⋙ minusSimplex =
      minusSimplex ⋙ precomp minus (minusSimplex.obj R) := by
  refine CategoryTheory.Functor.ext (fun X ↦ minusSimplex_obj_tensor X R) ?_
  intro X Y α
  exact minusSimplex_map_whiskerRight α R

end TauCeti.WalkingAdjunction
