/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic

/-!
# Exact pairings of endofunctors are adjunctions

In the monoidal category of endofunctors of `D`, whose tensor product `F ⊗ G` is `F ⋙ G`, an exact
pairing `(F, G)` is the same as an adjunction `F ⊣ G`: the coevaluation `𝟭 D ⟶ F ⋙ G` is the unit
and the evaluation `G ⋙ F ⟶ 𝟭 D` is the counit
(`CategoryTheory.exactPairingEquivAdjunction`).

So let `T : C ⥤ (D ⥤ D)` be a strong monoidal functor, that is, an action of `C` on `D`. An exact
pairing `(X, Y)` in `C` gives an adjunction `T.obj X ⊣ T.obj Y`
(`CategoryTheory.Functor.exactPairingAdjunction`), whose unit and counit are the images of the
coevaluation and the evaluation. If `C` is braided, then `(Y, X)` is an exact pairing too, so
`T.obj Y` is both a left and a right adjoint of `T.obj X`. Hence `T.obj X` preserves all limits, all
colimits and compact objects. If the coevaluation and the evaluation are isomorphisms, then
`T.obj X` is an equivalence.

This is the argument by which Fargues and Scholze show that the Hecke operators of a
representation and of its dual are adjoint on both sides.

For a left action in the sense of Mathlib's `MonoidalLeftAction`, the adjunction of an exact
pairing is `CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionLeftAdjunction`. A monoidal
functor to `D ⥤ D` is instead a right action.

## Main declarations

* `CategoryTheory.exactPairingEquivAdjunction`: exact pairings `(F, G)` of endofunctors are the
  adjunctions `F ⊣ G`.
* `CategoryTheory.Functor.exactPairingAdjunction`: the adjunction `T.obj X ⊣ T.obj Y` of an exact
  pairing `(X, Y)`.
* `CategoryTheory.Functor.exactPairingSwapAdjunction`: for braided `C`, the adjunction
  `T.obj Y ⊣ T.obj X` in the other direction.
* `CategoryTheory.Functor.isLeftAdjoint_obj_of_hasRightDual` and
  `CategoryTheory.Functor.isRightAdjoint_obj_of_hasRightDual`: if `X` has a right dual, then
  `T.obj X` is a left adjoint, and for braided `C` also a right adjoint.
* `TauCeti.IsCompactForCoproducts.obj_of_hasRightDual`: for braided `C`, if `X` has a right dual,
  then `T.obj X` preserves compact objects.
* `CategoryTheory.Functor.isEquivalence_obj_of_exactPairing`: `T.obj X` is an equivalence if the
  coevaluation and the evaluation are isomorphisms.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Theorem IX.2.2.
-/

public section

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v v₁ u u₁

namespace CategoryTheory

attribute [local instance] endofunctorMonoidalCategory

variable {D : Type u} [Category.{v} D] {F G : D ⥤ D}

/-- An adjunction `F ⊣ G` of endofunctors is an exact pairing `(F, G)`, with the unit as
coevaluation and the counit as evaluation. -/
@[instance_reducible]
def Adjunction.exactPairing (adj : F ⊣ G) : ExactPairing F G where
  coevaluation' := adj.unit
  evaluation' := adj.counit
  coevaluation_evaluation' := by ext A; simp
  evaluation_coevaluation' := by ext A; simp

/-- The coevaluation of the exact pairing of an adjunction is the unit. -/
@[simp]
theorem Adjunction.exactPairing_coevaluation (adj : F ⊣ G) :
    @ExactPairing.coevaluation _ _ _ F G adj.exactPairing = adj.unit :=
  (rfl)

/-- The evaluation of the exact pairing of an adjunction is the counit. -/
@[simp]
theorem Adjunction.exactPairing_evaluation (adj : F ⊣ G) :
    @ExactPairing.evaluation _ _ _ F G adj.exactPairing = adj.counit :=
  (rfl)

/-- An exact pairing `(F, G)` of endofunctors is an adjunction `F ⊣ G`, with the coevaluation as
unit and the evaluation as counit. -/
def ExactPairing.adjunction (F G : D ⥤ D) [ExactPairing F G] : F ⊣ G where
  unit := η_ F G
  counit := ε_ F G
  left_triangle_components A := by
    simpa [-ExactPairing.evaluation_coevaluation] using
      congr_app (ExactPairing.evaluation_coevaluation F G) A
  right_triangle_components A := by
    simpa [-ExactPairing.coevaluation_evaluation] using
      congr_app (ExactPairing.coevaluation_evaluation F G) A

/-- The unit of the adjunction of an exact pairing of endofunctors is the coevaluation. -/
@[simp]
theorem ExactPairing.adjunction_unit (F G : D ⥤ D) [ExactPairing F G] :
    (ExactPairing.adjunction F G).unit = η_ F G :=
  (rfl)

/-- The counit of the adjunction of an exact pairing of endofunctors is the evaluation. -/
@[simp]
theorem ExactPairing.adjunction_counit (F G : D ⥤ D) [ExactPairing F G] :
    (ExactPairing.adjunction F G).counit = ε_ F G :=
  (rfl)

/-- **Exact pairings of endofunctors are adjunctions.** An exact pairing `(F, G)` in the monoidal
category `D ⥤ D`, with `F ⊗ G = F ⋙ G`, is the same as an adjunction `F ⊣ G`. -/
def exactPairingEquivAdjunction (F G : D ⥤ D) : ExactPairing F G ≃ (F ⊣ G) where
  toFun _ := ExactPairing.adjunction F G
  invFun adj := adj.exactPairing
  left_inv _ := rfl
  right_inv _ := rfl

/-- `exactPairingEquivAdjunction` sends an exact pairing to its adjunction. -/
@[simp]
theorem exactPairingEquivAdjunction_apply (F G : D ⥤ D) (p : ExactPairing F G) :
    exactPairingEquivAdjunction F G p = ExactPairing.adjunction F G :=
  (rfl)

/-- The inverse of `exactPairingEquivAdjunction` sends an adjunction to its exact pairing. -/
@[simp]
theorem exactPairingEquivAdjunction_symm_apply (F G : D ⥤ D) (adj : F ⊣ G) :
    (exactPairingEquivAdjunction F G).symm adj = adj.exactPairing :=
  (rfl)

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (T : C ⥤ (D ⥤ D)) [T.Monoidal]

section Pairing

variable (X Y : C) [ExactPairing X Y]

/-- A strong monoidal functor `T : C ⥤ (D ⥤ D)` sends an exact pairing `(X, Y)` to an adjunction
`T.obj X ⊣ T.obj Y`: the adjunction of the image pairing `T.mapExactPairing X Y`. -/
def exactPairingAdjunction : T.obj X ⊣ T.obj Y :=
  letI := T.mapExactPairing X Y
  ExactPairing.adjunction (T.obj X) (T.obj Y)

/-- The unit of `T.exactPairingAdjunction X Y` is the image of the coevaluation. -/
@[simp]
theorem exactPairingAdjunction_unit :
    (T.exactPairingAdjunction X Y).unit = ε T ≫ T.map (η_ X Y) ≫ δ T X Y :=
  T.mapExactPairing_coevaluation X Y

/-- The counit of `T.exactPairingAdjunction X Y` is the image of the evaluation. -/
@[simp]
theorem exactPairingAdjunction_counit :
    (T.exactPairingAdjunction X Y).counit = μ T Y X ≫ T.map (ε_ X Y) ≫ η T :=
  T.mapExactPairing_evaluation X Y

/-- If the coevaluation and the evaluation of an exact pairing `(X, Y)` are isomorphisms, then
`T.obj X` is an equivalence. -/
theorem isEquivalence_obj_of_exactPairing [IsIso (η_ X Y)] [IsIso (ε_ X Y)] :
    (T.obj X).IsEquivalence := by
  have : IsIso (T.exactPairingAdjunction X Y).unit := by
    rw [exactPairingAdjunction_unit]
    infer_instance
  have : IsIso (T.exactPairingAdjunction X Y).counit := by
    rw [exactPairingAdjunction_counit]
    infer_instance
  exact (T.exactPairingAdjunction X Y).toEquivalence.isEquivalence_functor

section Braided

variable [BraidedCategory C]

/-- For braided `C`, an exact pairing `(X, Y)` also gives an adjunction `T.obj Y ⊣ T.obj X`: the
adjunction of the swapped pairing `(Y, X)`. Together with `exactPairingAdjunction`, the functor
`T.obj Y` is adjoint to `T.obj X` on both sides. -/
def exactPairingSwapAdjunction : T.obj Y ⊣ T.obj X :=
  letI := BraidedCategory.exactPairing_swap X Y
  T.exactPairingAdjunction Y X

/-- The unit of `T.exactPairingSwapAdjunction X Y` is the image of the coevaluation followed by the
inverse braiding. -/
@[simp]
theorem exactPairingSwapAdjunction_unit :
    (T.exactPairingSwapAdjunction X Y).unit =
      ε T ≫ T.map (η_ X Y ≫ (β_ Y X).inv) ≫ δ T Y X :=
  letI := BraidedCategory.exactPairing_swap X Y
  T.exactPairingAdjunction_unit Y X

/-- The counit of `T.exactPairingSwapAdjunction X Y` is the image of the braiding followed by the
evaluation. -/
@[simp]
theorem exactPairingSwapAdjunction_counit :
    (T.exactPairingSwapAdjunction X Y).counit =
      μ T X Y ≫ T.map ((β_ X Y).hom ≫ ε_ X Y) ≫ η T :=
  letI := BraidedCategory.exactPairing_swap X Y
  T.exactPairingAdjunction_counit Y X

end Braided

end Pairing

section Dual

variable (X : C)

/-- If `X` has a right dual, then `T.obj X` is a left adjoint. -/
theorem isLeftAdjoint_obj_of_hasRightDual [HasRightDual X] : (T.obj X).IsLeftAdjoint :=
  (T.exactPairingAdjunction X Xᘁ).isLeftAdjoint

/-- If `X` has a left dual, then `T.obj X` is a right adjoint. -/
theorem isRightAdjoint_obj_of_hasLeftDual [HasLeftDual X] : (T.obj X).IsRightAdjoint :=
  (T.exactPairingAdjunction (ᘁX) X).isRightAdjoint

/-- For braided `C`, if `X` has a right dual, then `T.obj X` is also a right adjoint. So it
preserves all limits, and all colimits by `isLeftAdjoint_obj_of_hasRightDual`. -/
theorem isRightAdjoint_obj_of_hasRightDual [BraidedCategory C] [HasRightDual X] :
    (T.obj X).IsRightAdjoint :=
  (T.exactPairingSwapAdjunction X Xᘁ).isRightAdjoint

end Dual

end Functor

end CategoryTheory

namespace TauCeti.IsCompactForCoproducts

attribute [local instance] endofunctorMonoidalCategory

variable {D : Type u} [Category.{v} D] [Preadditive D]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- For a strong monoidal functor `T : C ⥤ (D ⥤ D)` with `C` braided and an object `X` with a right
dual, the functor `T.obj X` preserves compact objects: its right adjoint `T.obj Xᘁ` is also a left
adjoint, so it preserves coproducts. -/
theorem obj_of_hasRightDual {A : D} (hA : IsCompactForCoproducts A) (T : C ⥤ (D ⥤ D)) [T.Monoidal]
    (X : C) [HasRightDual X] : IsCompactForCoproducts ((T.obj X).obj A) :=
  have := (T.exactPairingSwapAdjunction X Xᘁ).isLeftAdjoint
  hA.map_of_adjunction (T.exactPairingAdjunction X Xᘁ)

end TauCeti.IsCompactForCoproducts
