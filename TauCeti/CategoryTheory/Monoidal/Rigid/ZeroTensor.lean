/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Zero tensor products and duals

Let `A` be an object with a dual in a braided monoidal category with zero morphisms, and let `Z` be
an object with `A ⊗ Z = 0`. If tensoring preserves zero morphisms, the dual of `A` also has zero
tensor product with `Z`, and all morphisms `X ⊗ A ⟶ Z` and `A ⟶ Z` are zero.

The braiding is needed: it moves `A` past its dual. For the category of additive endofunctors of
`Ab × Ab`, with composition as tensor product, the functors `(X, Y) ↦ (Y, 0)` and
`(X, Y) ↦ (0, X)` are adjoint. The first one has composite zero with `(X, Y) ↦ (X, 0)`, and the
second one does not.

## Main results

* `CategoryTheory.Limits.IsZero.tensorObj_of_exactPairing`: if `A ⊗ Z = 0` and `B` is dual to `A`,
  then `B ⊗ Z = 0`.
* `CategoryTheory.Limits.IsZero.eq_zero_of_tensorObj`: if `A ⊗ Z = 0` and `A` has a dual, then all
  morphisms `X ⊗ A ⟶ Z` are zero.
* `CategoryTheory.Limits.IsZero.eq_zero_of_tensorObj_of_hom`: the case `A ⟶ Z`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.10
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Limits.IsZero

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [MonoidalCategory C] [BraidedCategory C]

/-- If `(A, B)` is an exact pairing in a braided category, tensoring with `B` preserves zero
morphisms and `A ⊗ Z` is zero, then `B ⊗ Z` is zero. -/
theorem tensorObj_of_exactPairing {A B Z : C} [ExactPairing A B]
    [(tensorLeft B).PreservesZeroMorphisms] (h : IsZero (A ⊗ Z)) : IsZero (B ⊗ Z) := by
  -- `B` is a retract of `B ⊗ A ⊗ B`, and the braiding brings `A` next to `Z`.
  have h₁ : IsZero ((B ⊗ A ⊗ B) ⊗ Z) :=
    ((tensorLeft B).map_isZero ((tensorLeft B).map_isZero h)).of_iso
      (α_ B (A ⊗ B) Z ≪≫ whiskerLeftIso B (whiskerRightIso (β_ A B) Z ≪≫ α_ B A Z))
  let r : Retract (B ⊗ Z) ((B ⊗ A ⊗ B) ⊗ Z) :=
    { i := ((ρ_ B).inv ≫ B ◁ η_ A B) ▷ Z
      r := ((α_ B A B).inv ≫ ε_ A B ▷ B ≫ (λ_ B).hom) ▷ Z
      retract := by simp [← comp_whiskerRight, ExactPairing.coevaluation_evaluation_assoc] }
  have : Mono r.i := mono_of_mono_fac r.retract
  exact IsZero.of_mono r.i h₁

/-- If `(A, B)` is an exact pairing in a braided category, tensoring with `B` preserves zero
morphisms and `A ⊗ Z` is zero, then every morphism `X ⊗ A ⟶ Z` is zero. The dual object `B` is an
explicit argument, because neither the hypothesis `h` nor the conclusion determines it. -/
theorem eq_zero_of_tensorObj {A X Z : C} (B : C) [ExactPairing A B]
    [(tensorLeft B).PreservesZeroMorphisms] (h : IsZero (A ⊗ Z)) (f : X ⊗ A ⟶ Z) : f = 0 :=
  (tensorRightHomEquiv X A B Z).injective
    ((h.tensorObj_of_exactPairing.of_iso (β_ Z B)).eq_of_tgt _ _)

/-- If `(A, B)` is an exact pairing in a braided category, tensoring with `B` preserves zero
morphisms and `A ⊗ Z` is zero, then every morphism `A ⟶ Z` is zero. -/
theorem eq_zero_of_tensorObj_of_hom {A Z : C} (B : C) [ExactPairing A B]
    [(tensorLeft B).PreservesZeroMorphisms] (h : IsZero (A ⊗ Z)) (f : A ⟶ Z) : f = 0 := by
  rw [← cancel_epi (λ_ A).hom, comp_zero]
  exact h.eq_zero_of_tensorObj B _

end CategoryTheory.Limits.IsZero
