/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative
import TauCeti.CategoryTheory.EqToHom

/-!
# The concrete inverse of negative simplex realization

The inverse of `minusSimplexIso` is `minusOrdinal`, the interpretation obtained
by reversing cells and evaluating positive paths at the empty ordinal.
Thus the negative hom-category's simplex isomorphism retains the concrete
finite-ordinal interpretation on every cell, as well as on objects.
Both composites are equal to identity functors, including at empty paths and
empty ordinals. In particular, the concrete interpretation is full and faithful,
and doubly whiskered units and counits act on `minusOrdinal` as opposite codegeneracies
and cofaces (`minusOrdinal_map_unit_whiskered`, `minusOrdinal_map_counit_whiskered`).

The comparison reuses the positive realization's inverse laws and the strict
cell-reversal isomorphism `homDuality`; it requires no second normal-form proof.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite Simplicial

/-- Concrete negative interpretation recovers every realized opposite simplex
map, including maps with empty ordinal boundaries, as an equality of functors. -/
@[simp]
theorem minusSimplex_comp_minusOrdinal :
    minusSimplex ⋙ minusOrdinal = 𝟭 AugmentedSimplexCategoryᵒᵖ := by
  rw [minusOrdinal]
  -- `swap minus = plus` holds definitionally across `dualHom` and `plusOrdinal.op`.
  erw [← Functor.assoc, minusSimplex_comp_dualHom]
  -- Uses (F ⋙ G).op = F.op ⋙ G.op and (𝟭 _).op = 𝟭 _.
  exact congrArg Functor.op plusSimplex_comp_plusOrdinal

/-- The strict inverse of negative realization is the concrete ordinal
interpretation on arbitrary presented cells, not only on alternating paths. -/
theorem minusSimplexIso_inverse_eq_minusOrdinal :
    minusSimplexIso.inverse = minusOrdinal := by
  apply minusSimplexIso.functor_comp_injective
  rw [← minusSimplexIso.unit_eq]
  simpa only [minusSimplexIso_functor] using minusSimplex_comp_minusOrdinal.symm

/-- Realization after negative ordinal interpretation fixes every negative
endopath and cell, as an equality of functors. -/
@[simp]
theorem minusOrdinal_comp_minusSimplex :
    minusOrdinal ⋙ minusSimplex = 𝟭 (minus ⟶ minus) := by
  rw [← minusSimplexIso_inverse_eq_minusOrdinal, ← minusSimplexIso_functor]
  exact minusSimplexIso.counit_eq

/-- Concrete negative ordinal interpretation is an isomorphism of categories,
so it is full, faithful and bijective on negative endopaths. -/
instance : minusOrdinal.IsIso := by
  rw [← minusSimplexIso_inverse_eq_minusOrdinal]
  exact minusSimplexIso.symm.isIso_functor

/-- Left-and-right whiskered units act on `minusOrdinal` as opposite codegeneracies
in `AugmentedSimplexCategory`. -/
theorem minusOrdinal_map_unit_whiskered (a b : ℕ) :
    minusOrdinal.map
        ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f)) ≍
      (_root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.σ (n := a + b) ⟨b, by omega⟩)).op := by
  rw [← Quiver.Hom.op_unop (minusOrdinal.map _), minusOrdinal_map]
  refine Quiver.Hom.op_heq ?_ ?_ ?_
  · rw [minusOrdinal_obj, Opposite.unop_op]
    refine plusOrdinal_obj_swapPath_of_length ?_
    simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
    omega
  · rw [minusOrdinal_obj, Opposite.unop_op]
    refine plusOrdinal_obj_swapPath_of_length ?_
    simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
    omega
  · refine (Functor.map_heq plusOrdinal ?_ ?_ ?_).trans
      (plusOrdinal_map_counit_whiskered a b)
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f_comp_g,
        swapPath_loopPow_f_g_comp_f]
      -- After exchanging endpoints, the path and cell wrappers compute to the displayed terms.
      rfl
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f_comp_g,
        swapPath_loopPow_f_g_comp_f]
      -- After exchanging endpoints, the path and cell wrappers compute to the displayed terms.
      rfl
    · refine (dualCell_whiskerLeft_whiskerRight_heq _ unit _).trans ?_
      rw [dualCell_unit, swapPath_loopPow_g_f_comp_g, swapPath_loopPow_f_g_comp_f]
      -- After exchanging endpoints, the path and cell wrappers compute to the displayed terms.
      rfl

/-- Nonempty left-and-right whiskered counits act on `minusOrdinal` as opposite cofaces
in `AugmentedSimplexCategory`. -/
theorem minusOrdinal_map_counit_whiskered {a b k : ℕ} (h : a + b = k + 1) :
    minusOrdinal.map (((g ≫ f).loopPow a ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      (_root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.δ (n := k) ⟨b, by omega⟩)).op := by
  rw [← Quiver.Hom.op_unop (minusOrdinal.map _), minusOrdinal_map]
  refine Quiver.Hom.op_heq ?_ ?_ ?_
  · rw [minusOrdinal_obj, Opposite.unop_op]
    refine plusOrdinal_obj_swapPath_of_length ?_
    simp only [length_comp, length_gf_loopPow, length_id]
    omega
  · rw [minusOrdinal_obj, Opposite.unop_op]
    refine plusOrdinal_obj_swapPath_of_length ?_
    simp only [length_comp, length_gf_loopPow, length_g, length_f]
    omega
  · refine (Functor.map_heq plusOrdinal ?_ ?_ ?_).trans
      (plusOrdinal_map_unit_whiskered h)
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f, swapPath_id]
      exact congrArg (_ ≫ ·) (swapPath_loopPow_g_f b)
    · rw [swapPath_comp, swapPath_comp, swapPath_loopPow_g_f, swapPath_comp, swapPath_g, swapPath_f]
      exact congrArg (_ ≫ ·) (swapPath_loopPow_g_f b)
    · refine (dualCell_whiskerLeft_whiskerRight_heq _ counit _).trans ?_
      rw [dualCell_counit, swapPath_loopPow_g_f, swapPath_loopPow_g_f]
      -- After exchanging endpoints, the path and cell wrappers compute to the displayed terms.
      rfl

end TauCeti.WalkingAdjunction
