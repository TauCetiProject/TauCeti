/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal

/-!
# Realization of horizontal composition in the positive hom-category

The inverse functors between the positive hom-category of the walking adjunction
and the augmented simplex category intertwine horizontal composition with ordinal
sum in reversed factor order. This file gives the realization direction on the
full two-variable functor, on arbitrary pairs of ordinal maps, and on left
ordinal whiskering. The formulas
include empty ordinals, so they also control composition with the empty path.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal-sum tensor product in Mathlib, the positive
interpretation of horizontal composition, and its strict inverse realization.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial
open scoped CategoryTheory.Prod

/-- Realization turns ordinal sum into path composition with reversed factors. -/
@[simp]
theorem plusSimplex_obj_tensor (X Y : AugmentedSimplexCategory) :
    plusSimplex.obj (X ⊗ Y) = plusSimplex.obj Y ≫ plusSimplex.obj X := by
  apply plusOrdinal.bijective_obj.injective
  rw [plusOrdinal_obj_plusSimplex_obj]
  rw [plusOrdinal_obj_comp, plusOrdinal_obj_plusSimplex_obj,
    plusOrdinal_obj_plusSimplex_obj]

/-- Realization carries ordinal sum to the full positive horizontal-composition
functor, reversing its factors. Both ordinal factors may be empty. -/
theorem tensor_comp_plusSimplex :
    tensor AugmentedSimplexCategory ⋙ plusSimplex =
      (plusSimplex.prod plusSimplex) ⋙
        CategoryTheory.Prod.swap (plus ⟶ plus) (plus ⟶ plus) ⋙
          Functor.uncurry.obj (precomposing plus plus plus) := by
  apply plusSimplexIso.symm.comp_functor_injective
  simp only [IsoCat.symm_functor, plusSimplexIso_inverse_eq_plusOrdinal]
  rw [Functor.assoc, plusSimplex_comp_plusOrdinal, Functor.comp_id,
    Functor.assoc, Functor.assoc, uncurry_precomposing_comp_plusOrdinal]
  -- The two swaps cancel; the remaining product is the product of the inverse laws.
  exact (congrArg (fun H : AugmentedSimplexCategory ⥤ AugmentedSimplexCategory ↦
    H.prod H ⋙ tensor AugmentedSimplexCategory) plusSimplex_comp_plusOrdinal).symm

/-- The realization of a tensor product of ordinal maps is horizontal pasting
of their realized cells in reversed order, with explicit path transports. -/
@[simp]
theorem plusSimplex_map_tensorHom {X Y R S : AugmentedSimplexCategory}
    (α : X ⟶ Y) (β : R ⟶ S) :
    plusSimplex.map (tensorHom α β) =
      eqToHom (plusSimplex_obj_tensor X R) ≫
        (plusSimplex.map β ▷ plusSimplex.obj X ≫
          plusSimplex.obj S ◁ plusSimplex.map α) ≫
            eqToHom (plusSimplex_obj_tensor Y S).symm := by
  exact Functor.congr_hom tensor_comp_plusSimplex (α ×ₘ β)

/-- Left whiskering an ordinal map realizes to right whiskering its cell.
Both the fixed ordinal and the ordinal map may have empty boundaries. -/
@[simp]
theorem plusSimplex_map_whiskerLeft (X : AugmentedSimplexCategory)
    {R S : AugmentedSimplexCategory} (β : R ⟶ S) :
    plusSimplex.map (X ◁ β) = eqToHom (plusSimplex_obj_tensor X R) ≫
      plusSimplex.map β ▷ plusSimplex.obj X ≫
        eqToHom (plusSimplex_obj_tensor X S).symm := by
  simpa only [id_tensorHom, plusSimplex.map_id, Bicategory.whiskerLeft_id,
    Category.comp_id] using plusSimplex_map_tensorHom (𝟙 X) β

end TauCeti.WalkingAdjunction
