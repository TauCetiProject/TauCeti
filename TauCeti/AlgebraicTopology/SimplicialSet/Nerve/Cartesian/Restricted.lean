/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.Bisimplicial
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.StrictSegal

/-!
# The restricted diagonal of the cartesian bisimplicial nerve

Restricting cartesian grids to their upper triangles gives a categorical equivalence
by Liu and Zheng's restricted-diagonal theorem. The ordinary nerve is strict Segal,
so restriction to the diagonal of a grid factors uniquely through this comparison.
Consequently, the gluing theorem for the map to the ordinary nerve can be tested on
the restricted diagonal. No closure assumptions on the two classes of morphisms
are needed for this reduction.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Definition 4.26, Theorem 4.27 and Corollary 0.2.
-/

public section

open CategoryTheory MonoidalClosed SSet

universe u v

namespace TauCeti

variable (C : Type u) [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- Restrict each cartesian grid to its upper triangle. -/
def cartesianNerveToRestrictedDiagonal :
    cartesianNerve C E₁ E₂ ⟶ restrictedDiagonal (cartesianBiNerve C E₁ E₂) :=
  (cartesianNerveIsoDiagonal C E₁ E₂).hom ≫ restrictedDiagonalMap _

/-- A square grid is restricted by precomposing its representing map with the inclusion
of the compactification bisimplex. -/
lemma cartesianNerveToRestrictedDiagonal_app_apply {n : SimplexCategoryᵒᵖ}
    (F : (cartesianNerve C E₁ E₂).obj n) :
    (cartesianNerveToRestrictedDiagonal C E₁ E₂).app n F =
      compactificationBisimplexToBisimplex.app n.unop ≫
        (cartesianNerveIsoDiagonal C E₁ E₂).hom.app n F :=
  restrictedDiagonalMap_app_apply _ _

/-- Restrict a compatible family of upper-triangular grids to the diagonal, by strict
descent of the diagonal map on square grids. -/
noncomputable def restrictedCartesianNerveToNerve :
    restrictedDiagonal (cartesianBiNerve C E₁ E₂) ⟶ nerve C :=
  (restrictedDiagonalHomEquiv _ _).symm
    ((cartesianNerveIsoDiagonal C E₁ E₂).inv ≫ cartesianNerveToNerve C E₁ E₂)

/-- The diagonal map on square grids factors through restriction to upper triangles. -/
@[reassoc (attr := simp)]
lemma cartesianNerveToRestrictedDiagonal_comp_restrictedCartesianNerveToNerve :
    cartesianNerveToRestrictedDiagonal C E₁ E₂ ≫ restrictedCartesianNerveToNerve C E₁ E₂ =
      cartesianNerveToNerve C E₁ E₂ := by
  rw [cartesianNerveToRestrictedDiagonal, restrictedCartesianNerveToNerve,
    Category.assoc, restrictedDiagonalMap_restrictedDiagonalHomEquiv_symm, Iso.hom_inv_id_assoc]

/-- The triangle characterizes the map on upper triangles uniquely. -/
theorem restrictedCartesianNerveToNerve_unique
    (w : restrictedDiagonal (cartesianBiNerve C E₁ E₂) ⟶ nerve C)
    (h : cartesianNerveToRestrictedDiagonal C E₁ E₂ ≫ w = cartesianNerveToNerve C E₁ E₂) :
    w = restrictedCartesianNerveToNerve C E₁ E₂ := by
  apply (restrictedDiagonalHomEquiv _ _).injective
  rw [restrictedDiagonalHomEquiv_apply, restrictedDiagonalHomEquiv_apply]
  apply (cancel_epi (cartesianNerveIsoDiagonal C E₁ E₂).hom).mp
  exact h.trans (cartesianNerveToRestrictedDiagonal_comp_restrictedCartesianNerveToNerve
    C E₁ E₂).symm

variable (Q : SSet.{max u v}) [Q.Quasicategory]

/-- Restriction to upper triangles is a categorical equivalence for arbitrary morphism
properties on an ordinary category. -/
theorem cartesianNerveToRestrictedDiagonal_isEquivalence_hoFunctor :
    (hoFunctor.map
      ((pre (cartesianNerveToRestrictedDiagonal C E₁ E₂)).app Q)).toFunctor.IsEquivalence := by
  rw [cartesianNerveToRestrictedDiagonal, pre_map, NatTrans.comp_app,
    Functor.map_comp, Cat.Hom.comp_toFunctor]
  have := restrictedDiagonalMap_isEquivalence_hoFunctor (cartesianBiNerve C E₁ E₂) Q
  let e := cartesianNerveIsoDiagonal C E₁ E₂
  have : IsIso ((pre e.hom).app Q) :=
    inferInstanceAs (IsIso ((internalHom.map e.hom.op).app Q))
  have : (hoFunctor.map ((pre e.hom).app Q)).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (asIso (hoFunctor.map ((pre e.hom).app Q)))).isEquivalence_functor
  infer_instance

/-- To test the gluing comparison against a quasicategory, it suffices to test its
factor on the restricted diagonal. -/
theorem cartesianNerveToNerve_isEquivalence_hoFunctor_iff_restricted :
    (hoFunctor.map ((pre (cartesianNerveToNerve C E₁ E₂)).app Q)).toFunctor.IsEquivalence ↔
      (hoFunctor.map
        ((pre (restrictedCartesianNerveToNerve C E₁ E₂)).app Q)).toFunctor.IsEquivalence := by
  rw [← cartesianNerveToRestrictedDiagonal_comp_restrictedCartesianNerveToNerve,
    pre_map, NatTrans.comp_app, Functor.map_comp, Cat.Hom.comp_toFunctor]
  have := cartesianNerveToRestrictedDiagonal_isEquivalence_hoFunctor C E₁ E₂ Q
  exact ⟨fun _ ↦ Functor.isEquivalence_of_comp_right _
    (hoFunctor.map ((pre (cartesianNerveToRestrictedDiagonal C E₁ E₂)).app Q)).toFunctor,
    fun _ ↦ inferInstance⟩

end TauCeti
