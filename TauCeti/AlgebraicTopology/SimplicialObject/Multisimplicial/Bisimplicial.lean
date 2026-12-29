/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial
public import TauCeti.AlgebraicTopology.SimplicialObject.Multisimplicial.Diagonal

/-!
# Two directions of a multisimplicial object

For any category `C`, `bisimplicialEquivalence` identifies a simplicial object in
simplicial objects with a diagram whose two directions are indexed by `Bool`.
The outer direction is `false` and the inner direction is `true`.
The natural isomorphism `bisimplicialEquivalenceCompMultisimplicialDiagonalIso`
identifies restriction to constant tuples with `diag`.

For a monoidal category, `externalProductCompMultisimplicialDiagonalIso` identifies
the diagonal of the external product in these directions with the pointwise tensor product.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4, for multisimplicial diagrams.
* `CategoryTheory.Pi.optionEquivalence` for splitting a product of categories.
* `CategoryTheory.Functor.currying` and `CategoryTheory.Equivalence.congrLeft`.
* `CategoryTheory.MonoidalCategory.externalProductCompDiagIso`.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.SimplicialObject

variable (C : Type u) [Category.{v} C]

/-- View the outer and inner degrees of a bisimplicial object as the entries at
`false` and `true` of a pair of simplex degrees indexed by `Bool`. -/
-- The component identities below need the degree of the transported object definitionally.
@[expose, simps! functor_obj_obj functor_obj_map functor_map_app inverse_obj_obj_obj
  inverse_obj_obj_map inverse_obj_map_app inverse_map_app_app]
def bisimplicialEquivalence :
    SimplicialObject (SimplicialObject C) ≌ ((Bool → SimplexCategoryᵒᵖ) ⥤ C) :=
  let e : (Bool → SimplexCategoryᵒᵖ) ≌ SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ :=
    { functor := Functor.prod' (Pi.eval _ false) (Pi.eval _ true)
      inverse := Functor.pi' (fun b => match b with
        | false => Prod.fst _ _
        | true => Prod.snd _ _)
      unitIso := NatIso.pi' (fun b => match b with
        | false => Iso.refl _
        | true => Iso.refl _)
      counitIso := Iso.refl _ }
  Functor.currying.trans e.symm.congrLeft

/-- After identifying the two indexing categories, the multisimplicial diagonal
is naturally isomorphic to the diagonal of bisimplicial objects. -/
def bisimplicialEquivalenceCompMultisimplicialDiagonalIso :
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

/-- Restricting the external product in the false and true directions to the diagonal
gives the pointwise tensor product, naturally in both simplicial objects. -/
def externalProductCompMultisimplicialDiagonalIso [MonoidalCategory C] :
    externalProductBifunctor SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ C ⋙
      (Functor.whiskeringLeft _ _ C).obj
        (Functor.prod' (Pi.eval (fun _ : Bool => SimplexCategoryᵒᵖ) false)
          (Pi.eval _ true)) ⋙ multisimplicialDiagonal Bool C ≅
      tensor (SimplicialObject C) :=
  -- Evaluation at false and true on constant tuples is the ordinary diagonal functor.
  externalProductCompDiagIso SimplexCategoryᵒᵖ C

/-- The hom component on a pair of diagrams is the identity in each degree. -/
@[simp]
lemma externalProductCompMultisimplicialDiagonalIso_hom_app_app [MonoidalCategory C]
    (X : SimplicialObject C × SimplicialObject C) (n : SimplexCategoryᵒᵖ) :
    ((externalProductCompMultisimplicialDiagonalIso C).hom.app X).app n =
      𝟙 (X.1.obj n ⊗ X.2.obj n) := (rfl)

/-- The inv component on a pair of diagrams is the identity in each degree. -/
@[simp]
lemma externalProductCompMultisimplicialDiagonalIso_inv_app_app [MonoidalCategory C]
    (X : SimplicialObject C × SimplicialObject C) (n : SimplexCategoryᵒᵖ) :
    ((externalProductCompMultisimplicialDiagonalIso C).inv.app X).app n =
      𝟙 (X.1.obj n ⊗ X.2.obj n) := (rfl)

end CategoryTheory.SimplicialObject
