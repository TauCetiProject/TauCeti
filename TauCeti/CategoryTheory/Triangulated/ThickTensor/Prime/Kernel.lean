/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor.Basic
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Prime.Basic

/-!
# Prime kernels and tensor zero-divisors

Primality of the zero ideal detects three conditions. Closure under tensoring forces left
tensoring to preserve zero morphisms, properness excludes a zero unit, and the prime property
excludes tensor zero-divisors. Pulling back this ideal gives prime kernels of monoidal
triangle functors.

## References

* A. Vishik, *Isotropic and numerical equivalence for Chow groups and Morava K-theories*,
  Theorem 5.13 (the prime-kernel argument).
-/

public section

namespace CategoryTheory

open Limits MonoidalCategory ObjectProperty TauCeti

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- The zero objects form a prime thick tensor ideal exactly when left tensoring preserves
zero morphisms, the unit is nonzero and there are no tensor zero-divisors on objects. -/
theorem ObjectProperty.isPrimeThickTensorIdeal_isZero_iff :
    IsPrimeThickTensorIdeal (IsZero (C := C)) ↔
      (∀ X : C, (tensorLeft X).PreservesZeroMorphisms) ∧
        ¬ IsZero (𝟙_ C) ∧ NoTensorZeroDivisors C := by
  constructor
  · intro h
    refine ⟨fun X ↦ ?_, not_prop_unit (IsZero (C := C)),
      noTensorZeroDivisors_iff.mpr fun _ _ ↦ h.prop_or_prop⟩
    exact Functor.preservesZeroMorphisms_of_map_zero_object
      (IsZero.isoZero (prop_tensor_of_tensorLE_top (P := IsZero (C := C)) X (isZero_zero C)))
  · rintro ⟨h, hu, ht⟩
    exact
      { ne_top := fun e ↦ hu ((eq_top_iff_prop_unit (IsZero (C := C))).mp e)
        prop_or_prop := fun {X Y} ↦ noTensorZeroDivisors_iff.mp ht X Y }

variable {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated]

/-- A monoidal triangle functor into a category with nonzero unit and no tensor zero-divisors
has prime kernel if left tensoring in the target preserves zero morphisms. -/
theorem Functor.isPrimeThickTensorIdeal_kernel
    [h : ∀ X : D, (tensorLeft X).PreservesZeroMorphisms]
    (hu : ¬ IsZero (𝟙_ D)) (ht : NoTensorZeroDivisors D) :
    F.kernel.IsPrimeThickTensorIdeal := by
  have := isPrimeThickTensorIdeal_isZero_iff.mpr ⟨h, hu, ht⟩
  infer_instance

/-- For an essentially surjective functor the three target conditions are also necessary. -/
theorem Functor.isPrimeThickTensorIdeal_kernel_iff [F.EssSurj] :
    F.kernel.IsPrimeThickTensorIdeal ↔
      (∀ X : D, (tensorLeft X).PreservesZeroMorphisms) ∧
        ¬ IsZero (𝟙_ D) ∧ NoTensorZeroDivisors D :=
  (isPrimeThickTensorIdeal_inverseImage_iff IsZero F).trans isPrimeThickTensorIdeal_isZero_iff

end CategoryTheory
