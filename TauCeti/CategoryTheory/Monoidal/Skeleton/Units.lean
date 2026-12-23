/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Units of the monoid of isomorphism classes

Let `C` be a braided monoidal category. An isomorphism `X ⊗ Y ≅ 𝟙_ C` makes the isomorphism class
of `X` a unit of the commutative monoid `CategoryTheory.Skeleton C`, with inverse the class of `Y`.
Each unit is of this form. Picard groups of objects with additional structure are such groups of
units.

## Main definitions

* `CategoryTheory.Skeleton.unitsMkOfTensorIsoUnit`: the unit given by `X ⊗ Y ≅ 𝟙_ C`.

## Main results

* `CategoryTheory.Skeleton.exists_unitsMkOfTensorIsoUnit_eq`: each unit is of this form.
* `CategoryTheory.Skeleton.unitsMkOfTensorIsoUnit_eq_unitsMkOfTensorIsoUnit_iff`: two such units
  are equal if and only if the objects are isomorphic.
* `CategoryTheory.Skeleton.unitsMkOfTensorIsoUnit_eq_one_iff`,
  `CategoryTheory.Skeleton.unitsMkOfTensorIsoUnit_mul_eq_iff` and
  `CategoryTheory.Skeleton.inv_unitsMkOfTensorIsoUnit`: triviality, products and inverses.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Skeleton

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {X Y X' Y' Z W : C}

/-- The unit of `Skeleton C` given by the class of an object `X` with a tensor inverse `Y`. -/
noncomputable def unitsMkOfTensorIsoUnit (e : X ⊗ Y ≅ 𝟙_ C) : (Skeleton C)ˣ :=
  Units.mkOfMulEqOne (toSkeleton X) (toSkeleton Y) <| by
    rw [← toSkeleton_tensorObj]
    exact Quotient.sound ⟨e⟩

@[simp]
theorem val_unitsMkOfTensorIsoUnit (e : X ⊗ Y ≅ 𝟙_ C) :
    (unitsMkOfTensorIsoUnit e : Skeleton C) = toSkeleton X :=
  (rfl)

theorem val_inv_unitsMkOfTensorIsoUnit (e : X ⊗ Y ≅ 𝟙_ C) :
    (↑(unitsMkOfTensorIsoUnit e)⁻¹ : Skeleton C) = toSkeleton Y :=
  (rfl)

/-- Each unit of `Skeleton C` is given by an object with a tensor inverse. -/
theorem exists_unitsMkOfTensorIsoUnit_eq (L : (Skeleton C)ˣ) :
    ∃ (X Y : C) (e : X ⊗ Y ≅ 𝟙_ C), unitsMkOfTensorIsoUnit e = L :=
  ⟨_, _, (Quotient.eq.mp L.val_inv).some, Units.ext <|
    (val_unitsMkOfTensorIsoUnit _).trans (Quotient.out_eq _)⟩

/-- The units given by `X` and `X'` are equal if and only if `X` and `X'` are isomorphic. -/
theorem unitsMkOfTensorIsoUnit_eq_unitsMkOfTensorIsoUnit_iff (e : X ⊗ Y ≅ 𝟙_ C)
    (e' : X' ⊗ Y' ≅ 𝟙_ C) :
    unitsMkOfTensorIsoUnit e = unitsMkOfTensorIsoUnit e' ↔ Nonempty (X ≅ X') := by
  rw [Units.ext_iff, val_unitsMkOfTensorIsoUnit, val_unitsMkOfTensorIsoUnit]
  exact Quotient.eq

/-- The unit given by `X` is trivial if and only if `X` is isomorphic to the monoidal unit. -/
theorem unitsMkOfTensorIsoUnit_eq_one_iff (e : X ⊗ Y ≅ 𝟙_ C) :
    unitsMkOfTensorIsoUnit e = 1 ↔ Nonempty (X ≅ 𝟙_ C) := by
  rw [Units.ext_iff, val_unitsMkOfTensorIsoUnit, Units.val_one, one_eq]
  exact Quotient.eq

/-- The product of the units given by `X` and `X'` is the unit given by `Z` if and only if `X ⊗ X'`
is isomorphic to `Z`. -/
theorem unitsMkOfTensorIsoUnit_mul_eq_iff (e : X ⊗ Y ≅ 𝟙_ C) (e' : X' ⊗ Y' ≅ 𝟙_ C)
    (f : Z ⊗ W ≅ 𝟙_ C) :
    unitsMkOfTensorIsoUnit e * unitsMkOfTensorIsoUnit e' = unitsMkOfTensorIsoUnit f ↔
      Nonempty (X ⊗ X' ≅ Z) := by
  rw [Units.ext_iff, Units.val_mul, val_unitsMkOfTensorIsoUnit, val_unitsMkOfTensorIsoUnit,
    val_unitsMkOfTensorIsoUnit, ← toSkeleton_tensorObj]
  exact Quotient.eq

/-- The inverse of the unit given by `X` with tensor inverse `Y` is the unit given by `Y`. -/
@[simp]
theorem inv_unitsMkOfTensorIsoUnit (e : X ⊗ Y ≅ 𝟙_ C) :
    (unitsMkOfTensorIsoUnit e)⁻¹ = unitsMkOfTensorIsoUnit ((β_ Y X) ≪≫ e) :=
  Units.ext <| by rw [val_inv_unitsMkOfTensorIsoUnit, val_unitsMkOfTensorIsoUnit]

end CategoryTheory.Skeleton
