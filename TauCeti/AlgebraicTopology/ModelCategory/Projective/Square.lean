/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Arrow
public import Mathlib.AlgebraicTopology.ModelCategory.Transport
public import TauCeti.CategoryTheory.Limits.Square

/-!
# The projective model structure on commutative squares

The projective model structure on `Square C` is transported from `Arrow (Arrow C)` through
`Square.arrowArrowEquivalence`. Weak equivalences and fibrations are levelwise at all four
vertices. Cofibrations and cofibrant objects have characterizations inherited from the two arrow
constructions.

The instances are scoped in `HomotopicalAlgebra.Projective`, since `Square C` carries other model
structures as well; use `open scoped HomotopicalAlgebra.Projective` to activate them.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Remark 2.3.24.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

open scoped HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

section WeakEquivalences

variable [CategoryWithWeakEquivalences C]

/-- Weak equivalences of squares are the inverse images of those on iterated arrows. -/
scoped instance categoryWithWeakEquivalencesSquare : CategoryWithWeakEquivalences (Square C) where
  weakEquivalences :=
    (weakEquivalences (Arrow (Arrow C))).inverseImage Square.arrowArrowEquivalence.functor

lemma weakEquivalences_square_def : weakEquivalences (Square C) =
    (weakEquivalences (Arrow (Arrow C))).inverseImage Square.arrowArrowEquivalence.functor := rfl

/-- A map of squares is a weak equivalence exactly when all four vertex maps are weak
equivalences. -/
@[simp]
lemma weakEquivalence_square_iff {S T : Square C} (φ : S ⟶ T) :
    WeakEquivalence φ ↔
      (WeakEquivalence φ.τ₁ ∧ WeakEquivalence φ.τ₃) ∧
      (WeakEquivalence φ.τ₂ ∧ WeakEquivalence φ.τ₄) := by
  calc
    WeakEquivalence φ ↔ WeakEquivalence (Square.arrowArrowEquivalence.functor.map φ) := by
      rw [weakEquivalence_iff, weakEquivalences_square_def, inverseImage_iff, weakEquivalence_iff]
    _ ↔ _ := by
      simp only [weakEquivalence_arrow_iff]
      -- The components of the image of `φ` are by definition the components of `φ`.
      exact Iff.rfl

end WeakEquivalences

section Fibrations

variable [CategoryWithFibrations C]

/-- Fibrations of squares are the inverse images of those on iterated arrows. -/
scoped instance categoryWithFibrationsSquare : CategoryWithFibrations (Square C) where
  fibrations :=
    (fibrations (Arrow (Arrow C))).inverseImage Square.arrowArrowEquivalence.functor

lemma fibrations_square_def : fibrations (Square C) =
    (fibrations (Arrow (Arrow C))).inverseImage Square.arrowArrowEquivalence.functor := rfl

/-- A map of squares is a fibration exactly when all four vertex maps are fibrations. -/
@[simp]
lemma fibration_square_iff {S T : Square C} (φ : S ⟶ T) :
    Fibration φ ↔
      (Fibration φ.τ₁ ∧ Fibration φ.τ₃) ∧
      (Fibration φ.τ₂ ∧ Fibration φ.τ₄) := by
  calc
    Fibration φ ↔ Fibration (Square.arrowArrowEquivalence.functor.map φ) := by
      rw [fibration_iff, fibrations_square_def, inverseImage_iff, fibration_iff]
    _ ↔ _ := by
      simp only [fibration_arrow_iff]
      -- The components of the image of `φ` are by definition the components of `φ`.
      exact Iff.rfl

/-- If fibrations in `C` are closed under isomorphisms, a square is projectively fibrant exactly
when its four objects are fibrant. -/
@[simp high]
lemma isFibrant_square_iff [HasTerminal C] [(fibrations C).RespectsIso] (S : Square C) :
    IsFibrant S ↔ (IsFibrant S.X₁ ∧ IsFibrant S.X₃) ∧ (IsFibrant S.X₂ ∧ IsFibrant S.X₄) := by
  let E := Square.arrowArrowEquivalence (C := C)
  have hE : IsTerminal (E.functor.obj (⊤_ (Square C))) :=
    terminalIsTerminal.isTerminalObj E.functor (⊤_ (Square C))
  calc
    IsFibrant S ↔ Fibration (E.functor.map (terminal.from S)) := by
      rw [isFibrant_iff, fibration_iff, fibrations_square_def, inverseImage_iff, fibration_iff]
    _ ↔ IsFibrant (E.functor.obj S) :=
      (isFibrant_iff_of_isTerminal (E.functor.map (terminal.from S)) hE).symm
    _ ↔ _ := by
      rw [isFibrant_arrow_iff, isFibrant_arrow_iff, isFibrant_arrow_iff]
      -- The vertices of `E.functor.obj S` are by definition the objects of `S`.
      exact Iff.rfl

end Fibrations

section Cofibrations

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]

/-- Projective cofibrations of squares are the inverse images of those on iterated arrows. -/
scoped instance categoryWithCofibrationsSquare : CategoryWithCofibrations (Square C) where
  cofibrations :=
    (cofibrations (Arrow (Arrow C))).inverseImage Square.arrowArrowEquivalence.functor

lemma cofibrations_square_def : cofibrations (Square C) =
    (cofibrations (Arrow (Arrow C))).inverseImage Square.arrowArrowEquivalence.functor := rfl

end Cofibrations

section Model

variable [ModelCategory C]

/-- The projective model structure on squares, transported through the iterated-arrow
equivalence. -/
scoped instance modelCategorySquare : ModelCategory (Square C) :=
  ModelCategory.transport Square.arrowArrowEquivalence rfl rfl rfl

/-- A map of squares, viewed as a map between maps of arrows from the left edge to the right edge,
is a projective cofibration exactly when its top-left component is a cofibration in `C`, the
relative latching map of its left edge is a cofibration in `C`, and its relative latching map in
`Arrow C` is a projective cofibration of arrows. The last condition is unfolded further by
`cofibration_arrow_iff`. -/
@[simp]
lemma cofibration_square_iff {S T : Square C} (φ : S ⟶ T) :
    Cofibration φ ↔ Cofibration φ.τ₁ ∧
      Cofibration (arrowLatchingMap (Square.arrowArrowEquivalence.functor.map φ).left) ∧
      Cofibration (arrowLatchingMap (Square.arrowArrowEquivalence.functor.map φ)) := by
  calc
    Cofibration φ ↔ Cofibration (Square.arrowArrowEquivalence.functor.map φ) := by
      rw [cofibration_iff, cofibrations_square_def, inverseImage_iff, cofibration_iff]
    _ ↔ _ := by
      rw [cofibration_arrow_iff (Square.arrowArrowEquivalence.functor.map φ),
        cofibration_arrow_iff (Square.arrowArrowEquivalence.functor.map φ).left, and_assoc]
      -- The top-left component of the image of `φ` is by definition `φ.τ₁`.
      exact Iff.rfl

/-- All four components of a projective cofibration of squares are cofibrations. -/
lemma cofibration_square_components {S T : Square C} (φ : S ⟶ T) (hφ : Cofibration φ) :
    (Cofibration φ.τ₁ ∧ Cofibration φ.τ₃) ∧ (Cofibration φ.τ₂ ∧ Cofibration φ.τ₄) := by
  have h : Cofibration (Square.arrowArrowEquivalence.functor.map φ) := by
    rwa [cofibration_iff, cofibrations_square_def, inverseImage_iff, ← cofibration_iff] at hφ
  have hl := ((cofibration_arrow_iff _).1 h).1
  have hr := cofibration_arrow_right _ h
  -- The components of the image of `φ` are by definition the components of `φ`.
  exact ⟨⟨((cofibration_arrow_iff _).1 hl).1, cofibration_arrow_right _ hl⟩,
    ((cofibration_arrow_iff _).1 hr).1, cofibration_arrow_right _ hr⟩

/-- A square is projectively cofibrant exactly when its top-left object is cofibrant, its left and
top maps are cofibrations, and the map from their pushout to its bottom-right object is a
cofibration. -/
@[simp high]
lemma isCofibrant_square_iff (S : Square C) :
    IsCofibrant S ↔ (IsCofibrant S.X₁ ∧ Cofibration S.f₁₃) ∧
      (Cofibration S.f₁₂ ∧
        Cofibration (pushout.desc S.f₃₄ S.f₂₄ S.fac.symm : pushout S.f₁₃ S.f₁₂ ⟶ S.X₄)) := by
  let E := Square.arrowArrowEquivalence (C := C)
  have hE : IsInitial (E.functor.obj (⊥_ (Square C))) :=
    initialIsInitial.isInitialObj E.functor (⊥_ (Square C))
  -- By definition of `E.functor`, the edges of `E.functor.obj S` are those of `S`, so both sides of
  -- `hd` are maps out of the pushout of `S.f₁₃` and `S.f₁₂`.
  have hd : arrowLatchingMap (E.functor.obj S).hom =
      (pushout.desc S.f₃₄ S.f₂₄ S.fac.symm : pushout S.f₁₃ S.f₁₂ ⟶ S.X₄) :=
    pushout.hom_ext ((inl_arrowLatchingMap _).trans (pushout.inl_desc _ _ _).symm)
      ((inr_arrowLatchingMap _).trans (pushout.inr_desc _ _ _).symm)
  calc
    IsCofibrant S ↔ Cofibration (E.functor.map (initial.to S)) := by
      rw [isCofibrant_iff, cofibration_iff, cofibrations_square_def, inverseImage_iff,
        cofibration_iff]
    _ ↔ IsCofibrant (E.functor.obj S) :=
      (isCofibrant_iff_of_isInitial (E.functor.map (initial.to S)) hE).symm
    _ ↔ IsCofibrant (E.functor.obj S).left ∧ Cofibration (E.functor.obj S).hom :=
      isCofibrant_arrow_iff _
    _ ↔ _ := by
      rw [isCofibrant_arrow_iff, cofibration_arrow_iff (E.functor.obj S).hom, hd]
      -- The edges of `E.functor.obj S` are by definition the maps `S.f₁₃` and `S.f₁₂`.
      exact Iff.rfl

end Model

end HomotopicalAlgebra.Projective
