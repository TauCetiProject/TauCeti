/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Full
public import TauCeti.AlgebraicTopology.SimplexCategory.Rigidity
public import Mathlib.CategoryTheory.IsoCat

/-!
# The positive hom-category of the walking adjunction

The realization `plusSimplex` is an isomorphism from the augmented simplex category
to the endomorphism category at `plus`. Faithfulness follows by distinguishing the
two cofaces of the interval: they realize to the two distinct insertions of the
generating unit. Fullness and bijectivity on objects then give a strict inverse.

The ordinal with `n` elements corresponds to `(fg)ⁿ`, including the empty ordinal
and the empty path. The inverse uses the unique preimage of each presented cell,
so both round trips are equalities of functors. It agrees with the concrete ordinal
interpretation `plusOrdinal` on both objects and cells: realizing and interpreting
back fixes the two interval vertices, which determine an object-preserving simplex
endofunctor.

Use Mathlib's `Functor.asIsomorphism` and `Functor.strictInv`, by Fernando Chu,
to package the strict inverse from fullness, faithfulness and the object bijection.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite Simplicial

private theorem plusSimplex_map_δ_zero_heq :
    plusSimplex.map (X := .of ⦋0⦌) (Y := .of ⦋1⦌)
      (SimplexCategory.δ (0 : Fin 2)) ≍ (f ≫ g) ◁ unit := by
  rw [plusSimplex_map_δ]
  refine (resolutionFace_heq_unit 1 0).trans ?_
  -- Basic.lean defines the identity 1-cell as Path.nil and composition as Path.comp.
  -- State the zero power with that identity to preserve the bicategory instance in rewrites.
  have h0 : (f ≫ g).loopPow 0 = 𝟙 plus := Quiver.Path.loopPow_zero _
  rw [h0, Quiver.Path.loopPow_one]
  simp only [whiskerRight_id, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact HEq.rfl

private theorem plusSimplex_map_δ_one_heq :
    plusSimplex.map (X := .of ⦋0⦌) (Y := .of ⦋1⦌)
      (SimplexCategory.δ (1 : Fin 2)) ≍ unit ▷ (f ≫ g) := by
  rw [plusSimplex_map_δ]
  refine (resolutionFace_heq_unit 0 1).trans ?_
  -- As above, Path.nil is the identity 1-cell by the CategoryStruct definition.
  have h0 : (f ≫ g).loopPow 0 = 𝟙 plus := Quiver.Path.loopPow_zero _
  rw [h0, Quiver.Path.loopPow_one, id_whiskerLeft]
  simp only [comp_whiskerRight, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact HEq.rfl

/-- Distinct augmented simplex maps give distinct presented cells of the walking
adjunction, including maps with empty source. -/
instance : plusSimplex.Faithful := by
  apply (Functor.faithful_iff_map_augmented_δ_zero_ne_map_augmented_δ_one _).2
  intro h
  exact unit_whiskerRight_ne_whiskerLeft_unit
    (eq_of_heq (plusSimplex_map_δ_one_heq.symm.trans
      ((heq_of_eq h.symm).trans plusSimplex_map_δ_zero_heq)))

/-- Every positive endopath and every cell are uniquely represented by an augmented
simplex object and map. -/
instance : plusSimplex.IsIso where
  bijective_obj := plusSimplex_obj_bijective

/-- The augmented simplex category is isomorphic to the positive endomorphism
category of the walking adjunction, with strict inverse functor laws. -/
def plusSimplexIso : IsoCat AugmentedSimplexCategory (plus ⟶ plus) :=
  plusSimplex.asIsomorphism

@[simp]
theorem plusSimplexIso_functor : plusSimplexIso.functor = plusSimplex := (rfl)

/-- The inverse sends a path to its finite ordinal, with the same object convention
as the concrete ordinal interpretation. -/
@[simp]
theorem plusSimplexIso_inverse_obj (p : plus ⟶ plus) :
    plusSimplexIso.inverse.obj p = plusOrdinal.obj p := by
  apply plusSimplex_obj_bijective.injective
  rw [plusSimplex_obj_plusOrdinal_obj]
  simpa only [Functor.comp_obj, Functor.id_obj, plusSimplexIso_functor] using
    Functor.congr_obj plusSimplexIso.counit_eq p

/-- Interpreting a realized augmented simplex map recovers that map, as an equality
of functors including the empty ordinal. -/
@[simp]
theorem plusSimplex_comp_plusOrdinal :
    plusSimplex ⋙ plusOrdinal = 𝟭 AugmentedSimplexCategory := by
  apply Functor.eq_id_of_obj_eq_of_map_augmented_δ _ plusOrdinal_obj_plusSimplex_obj
  · apply eq_of_heq
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    refine HEq.trans (b := plusOrdinal.map ((f ≫ g) ◁ unit)) ?_
      (heq_of_eq plusOrdinal_map_whiskerLeft_unit)
    simp only [Functor.comp_map]
    congr! 1
    exact eq_of_heq plusSimplex_map_δ_zero_heq
  · apply eq_of_heq
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    refine HEq.trans (b := plusOrdinal.map (unit ▷ (f ≫ g))) ?_
      (heq_of_eq plusOrdinal_map_unit_whiskerRight)
    simp only [Functor.comp_map]
    congr! 1
    exact eq_of_heq plusSimplex_map_δ_one_heq

/-- The strict inverse of positive realization is the concrete ordinal interpretation,
including its action on arbitrary presented cells. -/
theorem plusSimplexIso_inverse_eq_plusOrdinal :
    plusSimplexIso.inverse = plusOrdinal := by
  apply plusSimplexIso.functor_comp_injective
  rw [← plusSimplexIso.unit_eq]
  exact plusSimplex_comp_plusOrdinal.symm

/-- Realization after concrete ordinal interpretation fixes every positive path
and every cell, as an equality of functors. -/
@[simp]
theorem plusOrdinal_comp_plusSimplex :
    plusOrdinal ⋙ plusSimplex = 𝟭 (plus ⟶ plus) := by
  rw [← plusSimplexIso_inverse_eq_plusOrdinal, ← plusSimplexIso_functor]
  exact plusSimplexIso.counit_eq

/-- Concrete ordinal interpretation is an isomorphism of categories, so it is full
and faithful as well as bijective on positive endopaths. -/
instance : plusOrdinal.IsIso := by
  rw [← plusSimplexIso_inverse_eq_plusOrdinal]
  exact plusSimplexIso.symm.isIso_functor

end TauCeti.WalkingAdjunction
