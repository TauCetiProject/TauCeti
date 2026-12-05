/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.SingleObj

/-!
# The Karoubi envelope of a commutative ring as a one-object category

For a commutative ring `A`, the endomorphisms of each object of the Karoubi envelope of the
one-object category `SingleObj A` commute, since they are elements of `A`. In a preadditive
category whose endomorphisms commute, a biproduct `P ⊞ P` forces `P = 0`, since its endomorphisms
`fst ≫ inr` and `snd ≫ inl` commute only then. So no object of the Karoubi envelope with nonzero
idempotent has a biproduct with itself.

## Main results

* `CategoryTheory.Limits.isZero_of_hasBinaryBiproduct_of_comp_comm`.
* `CategoryTheory.Idempotents.Karoubi.singleObj_comp_comm`.
* `CategoryTheory.Idempotents.Karoubi.singleObj_not_hasBinaryBiproduct`.
-/

public section

namespace CategoryTheory

open Limits

universe u

/-- In a preadditive category, if the endomorphisms of `P ⊞ P` commute, then `P` is zero:
`fst ≫ inl = snd ≫ inr`, and composing with `inl` and `fst` gives `𝟙 P = 0`. -/
theorem Limits.isZero_of_hasBinaryBiproduct_of_comp_comm {C : Type*} [Category* C]
    [Preadditive C] {P : C} [HasBinaryBiproduct P P]
    (h : ∀ f g : P ⊞ P ⟶ P ⊞ P, f ≫ g = g ≫ f) : IsZero P := by
  have h₁ := h (biprod.fst ≫ biprod.inr) (biprod.snd ≫ biprod.inl)
  simp only [Category.assoc, biprod.inr_snd_assoc, biprod.inl_fst_assoc] at h₁
  rw [IsZero.iff_id_eq_zero]
  simpa using congr(biprod.inl ≫ $h₁ ≫ biprod.fst)

namespace Idempotents.Karoubi

variable {A : Type u} [CommRing A]

/-- **Endomorphisms in the Karoubi envelope of a commutative ring commute.** -/
theorem singleObj_comp_comm {P : Karoubi (SingleObj A)} (f g : P ⟶ P) : f ≫ g = g ≫ f :=
  Karoubi.hom_ext _ _ (by
    simp only [Karoubi.comp_f]
    exact mul_comm (G := A) _ _)

/-- In the Karoubi envelope of a commutative ring, an object with nonzero idempotent has no
biproduct with itself. -/
theorem singleObj_not_hasBinaryBiproduct (P : Karoubi (SingleObj A)) (hP : P.p ≠ 0) :
    ¬ HasBinaryBiproduct P P := by
  intro _
  have h := (isZero_of_hasBinaryBiproduct_of_comp_comm singleObj_comp_comm).eq_of_src (𝟙 P) 0
  exact hP (by simpa using Karoubi.hom_ext_iff.1 h)

end Idempotents.Karoubi

end CategoryTheory
