/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

import TauCeti.CategoryTheory.Monoidal.ZeroMorphisms
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Tensor zero-divisors

A tensor product can vanish even when both factors are nonzero. Testing identity morphisms
relates this phenomenon for objects to the corresponding question for morphisms. We use
`IsZero` so that no choice of zero object is required.

If the tensor unit is itself zero, a tensor product vanishes only when both factors do
(`CategoryTheory.Limits.IsZero.isZero_and_isZero_of_tensorUnit_of_tensorObj`).
For morphisms the analogous result
`CategoryTheory.Limits.IsZero.eq_zero_and_eq_zero_of_tensorUnit_of_tensorHom` rules out
tensor zero-divisors even without assuming that tensoring preserves zero morphisms.

## References

* A. Vishik, *Isotropic and numerical equivalence for Chow groups and Morava K-theories*,
  Proposition 5.2, Theorem 5.3 and Corollary 5.4.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace TauCeti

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

/-- Witnesses for an object to be a tensor zero-divisor. -/
theorem isTensorZeroDivisor_iff {X : C} :
    IsTensorZeroDivisor X ↔ ¬ IsZero X ∧ ∃ Y : C, ¬ IsZero Y ∧ IsZero (X ⊗ Y) :=
  Iff.rfl

/-- Witnesses for a morphism to be a tensor zero-divisor. -/
theorem isTensorZeroDivisorHom_iff [HasZeroMorphisms C] {X Y : C} {f : X ⟶ Y} :
    IsTensorZeroDivisorHom f ↔ f ≠ 0 ∧ ∃ (Z W : C) (g : Z ⟶ W), g ≠ 0 ∧ f ⊗ₘ g = 0 :=
  Iff.rfl

/-- The category-level condition excludes every object witness. -/
theorem noTensorZeroDivisors_def :
    NoTensorZeroDivisors C ↔ ∀ X : C, ¬ IsTensorZeroDivisor X :=
  Iff.rfl

/-- The category-level condition excludes every morphism witness. -/
theorem noTensorZeroDivisorsHom_def [HasZeroMorphisms C] :
    NoTensorZeroDivisorsHom C ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ¬ IsTensorZeroDivisorHom f :=
  Iff.rfl

/-- A zero tensor product of objects must have a zero factor precisely when there
are no tensor zero-divisors on objects. -/
theorem noTensorZeroDivisors_iff :
    NoTensorZeroDivisors C ↔ ∀ X Y : C, IsZero (X ⊗ Y) → IsZero X ∨ IsZero Y := by
  constructor
  · intro h X Y hxy
    exact or_iff_not_imp_left.mpr fun hx =>
      Classical.byContradiction fun hy => h X ⟨hx, Y, hy, hxy⟩
  · rintro h X ⟨hx, Y, hy, hxy⟩
    exact hy ((h X Y hxy).resolve_left hx)

/-- If the tensor unit is zero, then a tensor product is zero only when both of its factors
are zero. -/
theorem _root_.CategoryTheory.Limits.IsZero.isZero_and_isZero_of_tensorUnit_of_tensorObj
    (hu : IsZero (𝟙_ C)) {X Y : C} (hxy : IsZero (X ⊗ Y)) : IsZero X ∧ IsZero Y := by
  -- A zero unit is a retract of every object, so `X ⊗ 𝟙_ C` and `𝟙_ C ⊗ Y` are retracts
  -- of `X ⊗ Y`.
  have r := (hu.retract Y).map (tensorLeft X)
  have s := (hu.retract X).map (tensorRight Y)
  exact ⟨(ObjectProperty.prop_of_retract IsZero r hxy).of_iso (ρ_ X).symm,
    (ObjectProperty.prop_of_retract IsZero s hxy).of_iso (λ_ Y).symm⟩

/-- When the tensor unit is zero, a vanishing tensor product of morphisms forces both
morphisms to vanish, even if tensoring does not preserve zero morphisms. -/
theorem _root_.CategoryTheory.Limits.IsZero.eq_zero_and_eq_zero_of_tensorUnit_of_tensorHom
    [HasZeroMorphisms C] (hu : IsZero (𝟙_ C)) {X Y Z W : C}
    {f : X ⟶ Y} {g : Z ⟶ W} (h : f ⊗ₘ g = 0) : f = 0 ∧ g = 0 := by
  have e := (IsZero.iff_id_eq_zero _).mp hu
  constructor
  · have a := congrArg (fun k => (𝟙 X ⊗ₘ (0 : 𝟙_ C ⟶ Z)) ≫ k ≫
        (𝟙 Y ⊗ₘ (0 : W ⟶ 𝟙_ C))) h
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, comp_zero,
      zero_comp] at a
    apply (whiskerRight_tensorUnit_eq_zero_iff f).mp
    rw [← tensorHom_id, e]
    exact a
  · have a := congrArg (fun k => ((0 : 𝟙_ C ⟶ X) ⊗ₘ 𝟙 Z) ≫ k ≫
        ((0 : Y ⟶ 𝟙_ C) ⊗ₘ 𝟙 W)) h
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, comp_zero,
      zero_comp] at a
    apply (tensorUnit_whiskerLeft_eq_zero_iff g).mp
    rw [← id_tensorHom, e]
    exact a

/-- The zero-product criterion for tensor products of morphisms. -/
theorem noTensorZeroDivisorsHom_iff [HasZeroMorphisms C] :
    NoTensorZeroDivisorsHom C ↔ ∀ {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W),
      f ⊗ₘ g = 0 → f = 0 ∨ g = 0 := by
  constructor
  · intro h X Y Z W f g hfg
    exact or_iff_not_imp_left.mpr fun hf =>
      Classical.byContradiction fun hg => h f ⟨hf, Z, W, g, hg, hfg⟩
  · rintro h X Y f ⟨hf, Z, W, g, hg, hfg⟩
    exact hg ((h f g hfg).resolve_left hf)

/-- A zero tensor unit suffices to rule out tensor zero-divisors on morphisms.
In particular this applies to the zero category. -/
theorem _root_.CategoryTheory.Limits.IsZero.noTensorZeroDivisorsHom [HasZeroMorphisms C]
    (hu : IsZero (𝟙_ C)) : NoTensorZeroDivisorsHom C := by
  apply noTensorZeroDivisorsHom_iff.mpr
  intro X Y Z W f g h
  exact Or.inl (hu.eq_zero_and_eq_zero_of_tensorUnit_of_tensorHom h).1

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

/-- A strong monoidal functor preserving zero morphisms and reflecting zero objects
carries each tensor zero-divisor to a tensor zero-divisor. -/
theorem IsTensorZeroDivisor.map [HasZeroMorphisms C] [HasZeroMorphisms D]
    {X : C} (h : IsTensorZeroDivisor X) (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    (hF : ∀ X, IsZero (F.obj X) → IsZero X) :
    IsTensorZeroDivisor (F.obj X) := by
  obtain ⟨hx, Y, hy, hxy⟩ := h
  exact ⟨mt (hF X) hx, F.obj Y, mt (hF Y) hy,
    (F.map_isZero hxy).of_iso (Functor.Monoidal.μIso F X Y)⟩

end TauCeti

open TauCeti

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Absence of tensor zero-divisors descends along a strong monoidal functor preserving
zero morphisms and reflecting zero objects. -/
theorem noTensorZeroDivisors [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    (hF : ∀ X, IsZero (F.obj X) → IsZero X) (h : NoTensorZeroDivisors D) :
    NoTensorZeroDivisors C :=
  fun X hx => h (F.obj X) (hx.map F hF)

end CategoryTheory.Functor
