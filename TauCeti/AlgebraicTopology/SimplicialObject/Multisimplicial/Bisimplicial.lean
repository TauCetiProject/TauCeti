/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial
public import TauCeti.AlgebraicTopology.SimplicialObject.Multisimplicial.Diagonal
public import TauCeti.CategoryTheory.Pi.Bool

/-!
# Two directions of a multisimplicial object

For any category `C`, `bisimplicialEquivalence` identifies a simplicial object in
simplicial objects with a diagram whose two directions are indexed by `Bool`.
The outer direction is `false` and the inner direction is `true`.
The natural isomorphism `bisimplicialEquivalenceCompMultisimplicialDiagonalIso`
identifies restriction to constant tuples with `diag`.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4, for multisimplicial diagrams.
* Tau Ceti's `CategoryTheory.Pi.boolEquivalence` for splitting the two directions.
  Compare Mathlib's `CategoryTheory.Pi.optionEquivalence` for a product indexed by `Option J`.
* `CategoryTheory.Functor.currying` and `CategoryTheory.Equivalence.congrLeft`.
-/

public section

open CategoryTheory

universe v u

namespace CategoryTheory.SimplicialObject

variable (C : Type u) [Category.{v} C]

/-- View the outer and inner degrees of a bisimplicial object as the entries at
`false` and `true` of a pair of simplex degrees indexed by `Bool`. -/
-- The component identities below need the degree of the transported object definitionally.
@[expose, simps! functor_obj_obj functor_obj_map functor_map_app inverse_obj_obj_obj
  inverse_obj_obj_map inverse_obj_map_app inverse_map_app_app]
noncomputable def bisimplicialEquivalence :
    SimplicialObject (SimplicialObject C) ≌ ((Bool → SimplexCategoryᵒᵖ) ⥤ C) :=
  Functor.currying.trans (Pi.boolEquivalence (fun _ => SimplexCategoryᵒᵖ)).symm.congrLeft

/-- The forward unit map acts by the identity in each pair of degrees. -/
@[simp]
lemma bisimplicialEquivalence_unitIso_hom_app_app_app
    (X : SimplicialObject (SimplicialObject C)) (m n : SimplexCategoryᵒᵖ) :
    (((bisimplicialEquivalence C).unitIso.hom.app X).app m).app n =
      𝟙 ((X.obj m).obj n) := by
  simp [bisimplicialEquivalence, Equivalence.trans, Equivalence.symm,
    Pi.boolEquivalence]

/-- The inverse unit map acts by the identity in each pair of degrees. -/
@[simp]
lemma bisimplicialEquivalence_unitIso_inv_app_app_app
    (X : SimplicialObject (SimplicialObject C)) (m n : SimplexCategoryᵒᵖ) :
    (((bisimplicialEquivalence C).unitIso.inv.app X).app m).app n =
      𝟙 ((X.obj m).obj n) := by
  simp [bisimplicialEquivalence, Equivalence.trans, Equivalence.unitInv,
    Equivalence.symm, Pi.boolEquivalence]

/-- The forward counit map acts by transport along Boolean tuple reconstruction. -/
@[simp]
lemma bisimplicialEquivalence_counitIso_hom_app_app
    (Y : (Bool → SimplexCategoryᵒᵖ) ⥤ C) (n : Bool → SimplexCategoryᵒᵖ) :
    ((bisimplicialEquivalence C).counitIso.hom.app Y).app n =
      Y.map ((Pi.boolEquivalence (fun _ => SimplexCategoryᵒᵖ)).unitIso.inv.app n) := by
  simp [bisimplicialEquivalence, Equivalence.trans, Equivalence.symm]

/-- The inverse counit map acts by transport along Boolean tuple reconstruction. -/
@[simp]
lemma bisimplicialEquivalence_counitIso_inv_app_app
    (Y : (Bool → SimplexCategoryᵒᵖ) ⥤ C) (n : Bool → SimplexCategoryᵒᵖ) :
    ((bisimplicialEquivalence C).counitIso.inv.app Y).app n =
      Y.map ((Pi.boolEquivalence (fun _ => SimplexCategoryᵒᵖ)).unitIso.hom.app n) := by
  simp [bisimplicialEquivalence, Equivalence.trans, Equivalence.counitInv, Equivalence.symm]

/-- After identifying the two indexing categories, the multisimplicial diagonal
is naturally isomorphic to the diagonal of bisimplicial objects. -/
noncomputable def bisimplicialEquivalenceCompMultisimplicialDiagonalIso :
    (bisimplicialEquivalence C).functor ⋙ multisimplicialDiagonal Bool C ≅ diag C :=
  -- Uncurrying uses exactly the outer-then-inner composite in the definition of diag.
  Iso.refl _

/-- The diagonal comparison acts by the identity in each degree. -/
@[simp]
lemma bisimplicialEquivalenceCompMultisimplicialDiagonalIso_hom_app_app
    (X : SimplicialObject (SimplicialObject C)) (n : SimplexCategoryᵒᵖ) :
    ((bisimplicialEquivalenceCompMultisimplicialDiagonalIso C).hom.app X).app n =
      𝟙 ((X.obj n).obj n) := (rfl)

/-- The inverse comparison acts by the identity in each degree. -/
@[simp]
lemma bisimplicialEquivalenceCompMultisimplicialDiagonalIso_inv_app_app
    (X : SimplicialObject (SimplicialObject C)) (n : SimplexCategoryᵒᵖ) :
    ((bisimplicialEquivalenceCompMultisimplicialDiagonalIso C).inv.app X).app n =
      𝟙 ((X.obj n).obj n) := (rfl)

end CategoryTheory.SimplicialObject
