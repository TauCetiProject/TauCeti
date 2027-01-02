/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Rescaling a monoid object

Multiplying the unit of a monoid object by an invertible scalar `c` and its multiplication by `c⁻¹`
gives another monoid structure on the same object. A morphism `f` of monoid objects becomes the
morphism `(d * c⁻¹) • f` when its source is rescaled by `c` and its target by `d`.

## Main declarations

* `CategoryTheory.MonObj.rescale`: the rescaled monoid structure.
* `CategoryTheory.IsMonHom.rescale`: the rescaled morphism.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

namespace MonObj

section Semiring

variable {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- Rescale the unit of a monoid object by an invertible scalar and the multiplication by its
inverse. -/
@[instance_reducible]
def rescale {M : C} (h : MonObj M) (c : Rˣ) : MonObj M where
  one := (c : R) • η[M]
  mul := (↑c⁻¹ : R) • μ[M]
  one_mul := by simp [smul_smul]
  mul_one := by simp [smul_smul]
  mul_assoc := by simp [smul_smul]

variable {M : C} (h : MonObj M)

/-- The unit of a rescaled monoid object. -/
@[simp] theorem rescale_one (c : Rˣ) : (h.rescale c).one = (c : R) • η[M] := (rfl)

/-- The multiplication of a rescaled monoid object. -/
@[simp] theorem rescale_mul (c : Rˣ) : (h.rescale c).mul = (↑c⁻¹ : R) • μ[M] := (rfl)

/-- Rescaling by `1` changes nothing. -/
@[simp] theorem rescale_one_right : h.rescale (1 : Rˣ) = h := by
  ext; simp

end Semiring

variable {R : Type*} [CommSemiring R] [Linear R C] [MonoidalLinear R C] {M : C} (h : MonObj M)

/-- Rescaling twice is rescaling by the product. -/
@[simp] theorem rescale_rescale (c d : Rˣ) : (h.rescale c).rescale d = h.rescale (c * d) := by
  ext; simp [smul_smul]

end MonObj

variable {R : Type*} [CommSemiring R] [Linear R C] [MonoidalLinear R C]

/-- A morphism of monoid objects, multiplied by `d * c⁻¹`, is a morphism from the source rescaled by
`c` to the target rescaled by `d`. -/
theorem IsMonHom.rescale {M N : C} [hM : MonObj M] [hN : MonObj N] (f : M ⟶ N) [IsMonHom f]
    (c d : Rˣ) :
    @IsMonHom _ _ _ _ _ (hM.rescale c) (hN.rescale d) ((↑(d * c⁻¹) : R) • f) := by
  refine @IsMonHom.mk _ _ _ _ _ (hM.rescale c) (hN.rescale d) _ ?_ ?_
  · simp [smul_smul, mul_assoc]
  · have hcd : d * c⁻¹ * c⁻¹ = d⁻¹ * (d * c⁻¹ * (d * c⁻¹)) := by
      rw [mul_assoc d c⁻¹ (d * c⁻¹), inv_mul_cancel_left, mul_comm c⁻¹]
    simp only [MonObj.rescale_mul, Linear.smul_comp, Linear.comp_smul, IsMonHom.mul_hom,
      tensorHom_def, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, smul_smul,
      ← Units.val_mul, hcd]

end CategoryTheory
