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
tensor product with `Z`, and every morphism `X ⊗ A ⟶ Z` is zero.

The braiding is needed: it moves `A` past its dual. For the category of additive endofunctors of
`Ab × Ab`, with composition as tensor product, the functors `(X, Y) ↦ (Y, 0)` and
`(X, Y) ↦ (0, X)` are adjoint. The first one has composite zero with `(X, Y) ↦ (X, 0)`, and the
second one does not.

## Main results

* `TauCeti.isZero_tensorObj_of_exactPairing`: if `A ⊗ Z = 0` and `B` is dual to `A`, then
  `B ⊗ Z = 0`.
* `TauCeti.eq_zero_of_isZero_tensorObj`: if `A ⊗ Z = 0` and `A` has a dual, then all morphisms
  `X ⊗ A ⟶ Z` are zero.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.10
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [MonoidalCategory C] [BraidedCategory C]

/-- If `(A, B)` is an exact pairing in a braided category, tensoring with `B` preserves zero
morphisms and `A ⊗ Z` is zero, then `B ⊗ Z` is zero. -/
theorem isZero_tensorObj_of_exactPairing {A B Z : C} [ExactPairing A B]
    [(tensorLeft B).PreservesZeroMorphisms] (h : IsZero (A ⊗ Z)) : IsZero (B ⊗ Z) := by
  -- `B` is a retract of `B ⊗ A ⊗ B`, and the braiding brings `A` next to `Z`.
  have h₁ : IsZero ((B ⊗ A ⊗ B) ⊗ Z) :=
    ((tensorLeft B).map_isZero ((tensorLeft B).map_isZero h)).of_iso
      (α_ B (A ⊗ B) Z ≪≫ whiskerLeftIso B (whiskerRightIso (β_ A B) Z ≪≫ α_ B A Z))
  let r : Retract (B ⊗ Z) ((B ⊗ A ⊗ B) ⊗ Z) :=
    { i := ((ρ_ B).inv ≫ B ◁ η_ A B) ▷ Z
      r := ((α_ B A B).inv ≫ ε_ A B ▷ B ≫ (λ_ B).hom) ▷ Z
      retract := by simp [← comp_whiskerRight, ExactPairing.coevaluation_evaluation_assoc] }
  exact (IsZero.iff_id_eq_zero _).2 (by rw [← r.retract, h₁.eq_of_tgt r.i 0, zero_comp])

/-- If `A` has a right dual in a braided category, tensoring with this dual preserves zero
morphisms and `A ⊗ Z` is zero, then every morphism `X ⊗ A ⟶ Z` is zero. -/
theorem eq_zero_of_isZero_tensorObj {A X Z : C} [HasRightDual A]
    [(tensorLeft Aᘁ).PreservesZeroMorphisms] (h : IsZero (A ⊗ Z)) (f : X ⊗ A ⟶ Z) : f = 0 :=
  (tensorRightHomEquiv X A Aᘁ Z).injective
    (((isZero_tensorObj_of_exactPairing h).of_iso (β_ Z Aᘁ)).eq_of_tgt _ _)

end TauCeti
