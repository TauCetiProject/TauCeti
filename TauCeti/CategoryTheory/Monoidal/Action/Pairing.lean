/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Coherence
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Dual pairs acting by adjoint functors

An exact pairing in a monoidal category induces an adjunction between the corresponding
left-action functors on any acted-on category. Its unit and counit are the acted-on
coevaluation and evaluation, with the action unitors and associators. The counit formula and the
injectivity of the inverse adjunction equivalence give a criterion for equality of maps
into the action of the right adjoint. The acted-on evaluation is also computed on mates of morphisms
and on tensor products of pairings.

If an object `Z` has a right (left) dual, its action functor is therefore a right (left) adjoint
(`MonoidalLeftAction.isRightAdjoint_actionLeft`,
`MonoidalLeftAction.isLeftAdjoint_actionLeft`), as for the regular action in
`TauCeti.isRightAdjoint_tensorLeft` and `TauCeti.isLeftAdjoint_tensorLeft`. So over
a rigid monoidal category every action functor preserves all limits and colimits, and the action
is exact in the module variable.

The induced adjunction also shows that acting by an object with a left dual preserves projective
objects when the action of that dual preserves epimorphisms. In particular, every object of a
left rigid monoidal category acts projective-object preservingly [EGNO, Exercise 7.5.2].

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Proposition 7.1.6 (the adjunction of `Z* ⊙ -` and `Z ⊙ -` over a rigid category),
  Exercise 7.3.2 (exactness of the action in the module variable) and Exercise 7.5.2 (acting by
  an object of a rigid category preserves projective objects).
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

variable (X Y : C) [ExactPairing X Y]

/-- The unit of the adjunction induced by an exact pairing acting on a category. -/
noncomputable def actionPairingUnit (m : M) : m ⟶ X ⊙ₗ Y ⊙ₗ m :=
  (λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom

/-- The acted-on coevaluation is the composite of the inverse action unitor, the coevaluation
acting on the object, and the action associator. -/
@[reassoc] theorem actionPairingUnit_def (m : M) :
    actionPairingUnit X Y m = (λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom := by
  rw [actionPairingUnit]

/-- The counit of the adjunction induced by an exact pairing acting on a category. -/
noncomputable def actionPairingCounit (m : M) : Y ⊙ₗ X ⊙ₗ m ⟶ m :=
  (αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom

/-- The acted-on evaluation is the composite of the inverse action associator,
the evaluation acting on the object, and the action unitor. -/
@[reassoc] theorem actionPairingCounit_def (m : M) :
    actionPairingCounit X Y m = (αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom := by
  rw [actionPairingCounit]

/-- The unit and counit induced by an exact pairing satisfy the right triangle. -/
theorem actionPairing_right_triangle (m : M) :
    actionPairingUnit X Y (X ⊙ₗ m) ≫ X ⊴ₗ actionPairingCounit X Y m = 𝟙 _ := by
  simp only [actionPairingUnit, actionPairingCounit, actionHomRight_comp, Category.assoc]
  rw [reassoc_of% (evaluation_coevaluation_actionHom X Y m)]
  simp only [← actionHomRight_comp, Iso.inv_hom_id,
    actionHomRight_id, Category.comp_id]

/-- The unit and counit induced by an exact pairing satisfy the left triangle. -/
theorem actionPairing_left_triangle (m : M) :
    Y ⊴ₗ actionPairingUnit X Y m ≫ actionPairingCounit X Y (Y ⊙ₗ m) = 𝟙 _ := by
  simp only [actionPairingUnit, actionPairingCounit, actionHomRight_comp, Category.assoc]
  rw [reassoc_of% (coevaluation_evaluation_actionHom X Y m)]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rw [← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id]

/-- The acted-on coevaluation is natural in the acted-on object. -/
@[reassoc] theorem actionPairingUnit_naturality {m n : M} (f : m ⟶ n) :
    f ≫ actionPairingUnit X Y n = actionPairingUnit X Y m ≫ X ⊴ₗ Y ⊴ₗ f := by
  simp only [actionPairingUnit, Category.assoc]
  rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc]
  simp only [tensor_actionHomRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The acted-on evaluation is natural in the acted-on object. -/
@[reassoc] theorem actionPairingCounit_naturality {m n : M} (f : m ⟶ n) :
    Y ⊴ₗ X ⊴ₗ f ≫ actionPairingCounit X Y n = actionPairingCounit X Y m ≫ f := by
  simp only [actionPairingCounit, Category.assoc]
  rw [actionUnitIso_hom_naturality, ← action_exchange_assoc]
  simp only [tensor_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc]

/-- A morphism `s : Y ⊙ₗ a ⟶ m` is recovered from its transpose `a ⟶ X ⊙ₗ m` by acting by `Y` and
evaluating. -/
@[reassoc]
theorem actionPairing_transpose_eval {a m : M} (s : Y ⊙ₗ a ⟶ m) :
    Y ⊴ₗ (actionPairingUnit X Y a ≫ X ⊴ₗ s) ≫ actionPairingCounit X Y m = s := by
  rw [actionHomRight_comp, Category.assoc, actionPairingCounit_naturality,
    reassoc_of% actionPairing_left_triangle X Y a]

/-- An exact pairing induces an adjunction on any category with a monoidal left action. -/
noncomputable def actionLeftAdjunction : actionLeft M Y ⊣ actionLeft M X where
  unit :=
    { app := actionPairingUnit X Y
      naturality := fun _ _ f => by
        -- Expand the composed action functor maps to their underlying action morphisms.
        change f ≫ actionPairingUnit X Y _ = actionPairingUnit X Y _ ≫ X ⊴ₗ Y ⊴ₗ f
        exact actionPairingUnit_naturality X Y f }
  counit :=
    { app := actionPairingCounit X Y
      naturality := fun _ _ f => by
        -- Expand the composed action functor maps to their underlying action morphisms.
        change Y ⊴ₗ X ⊴ₗ f ≫ actionPairingCounit X Y _ = actionPairingCounit X Y _ ≫ f
        exact actionPairingCounit_naturality X Y f }
  left_triangle_components := actionPairing_left_triangle X Y
  right_triangle_components := actionPairing_right_triangle X Y

/-- The induced adjunction has the acted-on coevaluation as its unit. -/
@[simp] theorem actionLeftAdjunction_unit_app (m : M) :
    (actionLeftAdjunction (M := M) X Y).unit.app m = actionPairingUnit X Y m := by
  simp only [actionLeftAdjunction]
  rfl

/-- The induced adjunction has the acted-on evaluation as its counit. -/
@[simp] theorem actionLeftAdjunction_counit_app (m : M) :
    (actionLeftAdjunction (M := M) X Y).counit.app m = actionPairingCounit X Y m := by
  simp only [actionLeftAdjunction]
  rfl

/-- Two morphisms `f g : a ⟶ X ⊙ₗ m` are equal if they are equal after acting by `Y` and
composing with `actionPairingCounit X Y m`. -/
lemma eq_of_actionHomRight_comp_actionPairingCounit_eq {a m : M} {f g : a ⟶ X ⊙ₗ m}
    (h : Y ⊴ₗ f ≫ actionPairingCounit X Y m = Y ⊴ₗ g ≫ actionPairingCounit X Y m) :
    f = g := by
  -- The hom-equivalence is applied to an arbitrary arrow so both sides of the goal
  -- can be rewritten without unfolding the action functor at each occurrence.
  have key (k : a ⟶ (actionLeft M X).obj m) :
      ((actionLeftAdjunction (M := M) X Y).homEquiv a m).symm k =
        (actionLeft M Y).map k ≫ actionPairingCounit X Y m := by
    rw [Adjunction.homEquiv_counit, actionLeftAdjunction_counit_app]
  apply ((actionLeftAdjunction (M := M) X Y).homEquiv a m).symm.injective
  exact (key f).trans (h.trans (key g).symm)

/-- The acted-on evaluation agrees with tensor evaluation after the action associators. -/
@[reassoc] theorem actionPairingCounit_tensor (A : C) (m : M) :
    Y ⊴ₗ (αₗ X A m).hom ≫ actionPairingCounit X Y (A ⊙ₗ m) =
      (αₗ Y (X ⊗ A) m).inv ≫
        ((α_ Y X A).inv ≫ ε_ X Y ▷ A ≫ (λ_ A).hom) ⊵ₗ m := by
  simp only [actionPairingCounit, comp_actionHomLeft, Category.assoc,
    whiskerRight_actionHomLeft, leftUnitor_actionHom, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (associator_actionHom_inv_hom Y X A m)]

/-! ### Mates and tensor products of pairings -/

/-- Acting by the left mate of `f` and then evaluating is acting by `f` and then evaluating. -/
@[reassoc]
theorem actionHomRight_leftMate_comp_actionPairingCounit {X X' Y Y' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (f : X ⟶ Y) (m : M) :
    X ⊴ₗ ExactPairing.leftMate pX pY f ⊵ₗ m ≫ actionPairingCounit X' X m =
      f ⊵ₗ (Y' ⊙ₗ m) ≫ actionPairingCounit Y' Y m := by
  simp only [actionPairingCounit_def, actionHomLeft_action, actionHomRight_actionHomLeft,
    Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
    ExactPairing.leftMate_comp_evaluation]

/-- The acted-on evaluation of the pairing of the unit object with itself is given by the action
unitors. -/
theorem actionPairingCounit_unit (m : M) :
    actionPairingCounit (𝟙_ C) (𝟙_ C) m = (λₗ (𝟙_ C ⊙ₗ m)).hom ≫ (λₗ m).hom := by
  rw [actionPairingCounit_def, TauCeti.ExactPairing.unit_evaluation, ← unitors_equal,
    leftUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc]

/-- The acted-on evaluation of a tensor product of exact pairings evaluates the inner factors
first and the outer factors second. -/
theorem actionPairingCounit_tensorObj (X Y X' Y' : C) [ExactPairing X Y] [ExactPairing X' Y']
    (m : M) :
    actionPairingCounit (X ⊗ X') (Y' ⊗ Y) m =
      (αₗ Y' Y ((X ⊗ X') ⊙ₗ m)).hom ≫ Y' ⊴ₗ Y ⊴ₗ (αₗ X X' m).hom ≫
        Y' ⊴ₗ actionPairingCounit X Y (X' ⊙ₗ m) ≫ actionPairingCounit X' Y' m := by
  rw [← actionHomRight_comp_assoc, actionPairingCounit_tensor, actionHomRight_comp_assoc,
    actionHomRight_actionHomLeft_assoc, actionPairingCounit_def X' Y', Iso.hom_inv_id_assoc,
    ← associator_actionHom_hom_inv_assoc, actionPairingCounit_def,
    ExactPairing.tensor_evaluation_eq_comp]
  simp only [comp_actionHomLeft, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id_assoc]

/-! ### Exactness in the module variable

Over a rigid monoidal category, each action functor `actionLeft M Z` is a left adjoint and a right
adjoint, by the adjunctions of the exact pairings `(Z, Zᘁ)` and `(ᘁZ, Z)`. It therefore preserves
all limits and colimits; for an abelian category `M` it is exact. -/

/-- If `Z` has a right dual, the action functor of `Z` is a right adjoint: it is right adjoint to
the action functor of `Zᘁ`. -/
instance isRightAdjoint_actionLeft (Z : C) [HasRightDual Z] :
    (actionLeft M Z).IsRightAdjoint :=
  (actionLeftAdjunction (M := M) Z Zᘁ).isRightAdjoint

/-- If `Z` has a left dual, the action functor of `Z` is a left adjoint: it is left adjoint to the
action functor of `ᘁZ`. -/
instance isLeftAdjoint_actionLeft (Z : C) [HasLeftDual Z] :
    (actionLeft M Z).IsLeftAdjoint :=
  (actionLeftAdjunction (M := M) (ᘁZ) Z).isLeftAdjoint

/-- Acting by an object with a left dual preserves projective objects if the dual's action
preserves epimorphisms. In particular, this holds over a left rigid monoidal category
[EGNO, Exercise 7.5.2]. -/
instance preservesProjectiveObjects_actionLeft (X : C) [HasLeftDual X]
    [(actionLeft M (ᘁX)).PreservesEpimorphisms] :
    (actionLeft M X).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (actionLeftAdjunction (M := M) (ᘁX) X)

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
