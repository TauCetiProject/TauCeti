/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Tensor zero-divisors

A tensor product can vanish even when both factors are nonzero. Testing identity morphisms
relates this phenomenon for objects to the corresponding question for morphisms. We use
`IsZero` so that no choice of zero object is required.

## References

* A. Vishik, *Isotropic and numerical equivalence for Chow groups and Morava K-theories*,
  Proposition 5.2, Theorem 5.3 and Corollary 5.4.
-/

public section

namespace CategoryTheory

open Limits MonoidalCategory

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A nonzero object annihilating a nonzero object on its right. -/
def IsTensorZeroDivisor (X : C) : Prop :=
  ¬ IsZero X ∧ ∃ Y : C, ¬ IsZero Y ∧ IsZero (X ⊗ Y)

/-- A nonzero morphism annihilating a nonzero morphism on its right. -/
def IsTensorZeroDivisorHom [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) : Prop :=
  f ≠ 0 ∧ ∃ (Z W : C) (g : Z ⟶ W), g ≠ 0 ∧ f ⊗ₘ g = 0

/-- No two nonzero objects have zero tensor product. -/
def NoTensorZeroDivisors (C : Type*) [Category* C] [MonoidalCategory C] : Prop :=
  ∀ X : C, ¬ IsTensorZeroDivisor X

/-- No two nonzero morphisms have zero tensor product. -/
def NoTensorZeroDivisorsHom (C : Type*) [Category* C] [MonoidalCategory C]
    [HasZeroMorphisms C] : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ¬ IsTensorZeroDivisorHom f

/-- The identity of a tensor zero-divisor is a tensor zero-divisor. -/
theorem IsTensorZeroDivisor.id [HasZeroMorphisms C] {X : C} (h : IsTensorZeroDivisor X) :
    IsTensorZeroDivisorHom (𝟙 X) := by
  obtain ⟨hx, Y, hy, hxy⟩ := h
  refine ⟨mt (IsZero.iff_id_eq_zero _).mpr hx, Y, Y, 𝟙 Y,
    mt (IsZero.iff_id_eq_zero _).mpr hy, ?_⟩
  rw [id_tensorHom_id, ← IsZero.iff_id_eq_zero]
  exact hxy

/-- Absence of tensor zero-divisors on morphisms implies absence on objects. -/
theorem NoTensorZeroDivisorsHom.toObj [HasZeroMorphisms C] (h : NoTensorZeroDivisorsHom C) :
    NoTensorZeroDivisors C :=
  fun X hx => h (𝟙 X) hx.id

/-- Absence of tensor zero-divisors descends along a strong monoidal functor preserving
zero morphisms and reflecting zero objects. -/
theorem NoTensorZeroDivisors.of_map [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    (hF : ∀ X, IsZero (F.obj X) → IsZero X) (h : NoTensorZeroDivisors D) :
    NoTensorZeroDivisors C := by
  rintro X ⟨hx, Y, hy, hxy⟩
  exact h (F.obj X) ⟨mt (hF X) hx, F.obj Y, mt (hF Y) hy,
    (F.map_isZero hxy).of_iso (Functor.Monoidal.μIso F X Y)⟩

end CategoryTheory
