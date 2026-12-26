/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.UpperExt
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.UpperGluing
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition

/-!
# Upper triangular cartesian diagrams model the restricted diagonal

The rectangle map is an isomorphism of simplicial sets. Under this isomorphism,
the abstract comparison by strict Segal descent is the concrete map evaluating the
diagram on the diagonal. The categorical equivalence of Liu and Zheng therefore
allows one to replace square grids by triangular diagrams in the gluing theorem.
-/

open CategoryTheory MonoidalClosed SSet

universe u v

namespace TauCeti

variable (C : Type u) [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- The upper triangular nerve is a concrete model of the restricted diagonal. -/
public instance : IsIso (upperCartesianNerveToRestricted C E₁ E₂) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n ↦ (isIso_iff_bijective _).2 ?_
  exact ⟨upperCartesianNerveToRestricted_app_injective C E₁ E₂ n,
    upperCartesianNerveToRestricted_app_surjective C E₁ E₂ n⟩

/-- The ordinary chain on the diagonal of a triangular diagram. -/
@[expose]
public def upperCartesianNerveToNerve : upperCartesianNerve C E₁ E₂ ⟶ nerve C where
  app n := TypeCat.ofHom fun F ↦
    (show Monotone (fun i : Fin (n.unop.len + 1) ↦
      (⟨(i, i), le_rfl⟩ : cartesianBiNerve.Index n.unop.len)) from
      fun _ _ h ↦ ⟨h, h⟩).functor ⋙ F.val
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
public theorem cartesianNerveToUpper_comp_upperCartesianNerveToNerve :
    cartesianNerveToUpper C E₁ E₂ ≫ upperCartesianNerveToNerve C E₁ E₂ =
      cartesianNerveToNerve C E₁ E₂ := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_)
  exact (cartesianNerveToNerve_app_apply F).symm

/-- Strict descent from square grids agrees with the concrete diagonal map. -/
@[reassoc (attr := simp)]
public theorem upperCartesianNerveToRestricted_comp_restrictedCartesianNerveToNerve :
    upperCartesianNerveToRestricted C E₁ E₂ ≫ restrictedCartesianNerveToNerve C E₁ E₂ =
      upperCartesianNerveToNerve C E₁ E₂ := by
  rw [← IsIso.eq_inv_comp]
  symm
  apply restrictedCartesianNerveToNerve_unique
  rw [← cartesianNerveToUpper_comp_upperCartesianNerveToRestricted,
    Category.assoc, IsIso.hom_inv_id_assoc, cartesianNerveToUpper_comp_upperCartesianNerveToNerve]

variable (Q : SSet.{max u v}) [Q.Quasicategory]

/-- Restricting square grids to the upper triangle is a categorical equivalence. -/
public theorem cartesianNerveToUpper_isEquivalence_hoFunctor :
    (hoFunctor.map ((pre (cartesianNerveToUpper C E₁ E₂)).app Q)).toFunctor.IsEquivalence := by
  have h := cartesianNerveToRestrictedDiagonal_isEquivalence_hoFunctor C E₁ E₂ Q
  rw [← cartesianNerveToUpper_comp_upperCartesianNerveToRestricted,
    pre_map, NatTrans.comp_app, Functor.map_comp, Cat.Hom.comp_toFunctor] at h
  let e := upperCartesianNerveToRestricted C E₁ E₂
  have := isEquivalence_hoFunctor_map_pre_of_isIso e Q
  exact Functor.isEquivalence_of_comp_left (hoFunctor.map ((pre e).app Q)).toFunctor _

/-- It suffices to prove categorical equivalence for the diagonal map of triangular
diagrams, with the same target quasicategory. -/
public theorem cartesianNerveToNerve_isEquivalence_hoFunctor_iff_upper :
    (hoFunctor.map ((pre (cartesianNerveToNerve C E₁ E₂)).app Q)).toFunctor.IsEquivalence ↔
      (hoFunctor.map
        ((pre (upperCartesianNerveToNerve C E₁ E₂)).app Q)).toFunctor.IsEquivalence := by
  rw [← cartesianNerveToUpper_comp_upperCartesianNerveToNerve]
  exact isEquivalence_hoFunctor_map_pre_comp_iff _ _ _
    (cartesianNerveToUpper_isEquivalence_hoFunctor C E₁ E₂ Q)

end TauCeti
