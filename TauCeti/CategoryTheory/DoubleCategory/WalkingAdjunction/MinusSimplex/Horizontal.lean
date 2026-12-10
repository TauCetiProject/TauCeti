/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex.Whiskering
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex.Ordinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.Negative

/-!
# Realization of negative horizontal composition

The isomorphism between the opposite augmented simplex category and the negative
hom-category of the walking adjunction carries ordinal sum to horizontal
composition with reversed factors. The comparison is an equality of full
two-variable functors, and its cell formula displays the path transports.
Both factors may be empty ordinals.

Left ordinal whiskering realizes to right path whiskering. Together with the
right ordinal whiskering comparison, this describes both one-variable
specializations of negative horizontal composition.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal-sum tensor product and Fernando Chu's strict
isomorphism cancellation in Mathlib, together with the negative ordinal
interpretation and its strict inverse realization.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory MonoidalCategory Simplicial
open scoped CategoryTheory.Prod

/-- Negative realization carries the full ordinal-sum functor to horizontal
composition with reversed factors, including empty ordinal factors. -/
theorem tensor_comp_minusSimplex :
    tensor AugmentedSimplexCategoryᵒᵖ ⋙ minusSimplex =
      (minusSimplex.prod minusSimplex) ⋙
        CategoryTheory.Prod.swap (minus ⟶ minus) (minus ⟶ minus) ⋙
          Functor.uncurry.obj (precomposing minus minus minus) := by
  apply minusSimplexIso.symm.comp_functor_injective
  simp only [IsoCat.symm_functor, minusSimplexIso_inverse_eq_minusOrdinal]
  rw [Functor.assoc, minusSimplex_comp_minusOrdinal, Functor.comp_id,
    Functor.assoc, Functor.assoc, uncurry_precomposing_comp_minusOrdinal]
  -- The swaps cancel, leaving the product of the two strict inverse identities.
  exact (congrArg (fun H : AugmentedSimplexCategoryᵒᵖ ⥤ AugmentedSimplexCategoryᵒᵖ ↦
    H.prod H ⋙ tensor AugmentedSimplexCategoryᵒᵖ) minusSimplex_comp_minusOrdinal).symm

/-- A tensor product of opposite ordinal maps realizes to horizontal pasting
of the negative cells in reversed order, with explicit boundary transports. -/
@[simp]
theorem minusSimplex_map_tensorHom {X Y R S : AugmentedSimplexCategoryᵒᵖ}
    (α : X ⟶ Y) (β : R ⟶ S) :
    minusSimplex.map (tensorHom α β) =
      eqToHom (minusSimplex_obj_tensor X R) ≫
        (minusSimplex.map β ▷ minusSimplex.obj X ≫
          minusSimplex.obj S ◁ minusSimplex.map α) ≫
            eqToHom (minusSimplex_obj_tensor Y S).symm := by
  exact Functor.congr_hom tensor_comp_minusSimplex (α ×ₘ β)

/-- Left whiskering an opposite ordinal map realizes to right whiskering its
negative cell by the realized fixed ordinal. -/
theorem minusSimplex_map_whiskerLeft (R : AugmentedSimplexCategoryᵒᵖ)
    {X Y : AugmentedSimplexCategoryᵒᵖ} (α : X ⟶ Y) :
    minusSimplex.map (R ◁ α) = eqToHom (minusSimplex_obj_tensor R X) ≫
      minusSimplex.map α ▷ minusSimplex.obj R ≫
        eqToHom (minusSimplex_obj_tensor R Y).symm := by
  have h := minusSimplex_map_tensorHom (𝟙 R) α
  simpa only [id_tensorHom, minusSimplex.map_id, Bicategory.whiskerLeft_id,
    Category.comp_id] using h

/-- Left ordinal sum followed by negative realization is postcomposition by
the realized fixed ordinal, as an equality of full functors. -/
theorem tensorLeft_comp_minusSimplex (R : AugmentedSimplexCategoryᵒᵖ) :
    tensorLeft R ⋙ minusSimplex =
      minusSimplex ⋙ postcomp minus (minusSimplex.obj R) := by
  refine CategoryTheory.Functor.ext (fun X ↦ minusSimplex_obj_tensor R X) ?_
  intro X Y α
  exact minusSimplex_map_whiskerLeft R α

end TauCeti.WalkingAdjunction
