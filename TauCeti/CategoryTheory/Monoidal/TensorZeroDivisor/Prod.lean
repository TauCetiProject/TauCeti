/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor.Basic
public import TauCeti.CategoryTheory.Products.Basic

/-!
# Tensor zero-divisors in product categories

For monoidal categories `C` and `D` with zero objects, the product `C × D` has no tensor
zero-divisors on objects exactly when neither factor has any and at least one of the two tensor
units is zero (`TauCeti.noTensorZeroDivisors_prod_iff`). Tensor products and zero objects of
`C × D` are both computed componentwise.

The condition on the units appears because `(𝟙, 0) ⊗ (0, 𝟙)` is always zero: if both units are
nonzero, then `(𝟙, 0)` is a tensor zero-divisor
(`TauCeti.isTensorZeroDivisor_tensorUnit_zero`). Zero objects are not assumed to be absorbing
for the tensor product.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Prod ZeroObject

variable {C D : Type*} [Category* C] [Category* D]

namespace TauCeti

variable [MonoidalCategory C] [MonoidalCategory D] [HasZeroObject C] [HasZeroObject D]

/-- If both tensor units are nonzero, then `(𝟙, 0)` is a tensor zero-divisor in the product
category: it annihilates the nonzero object `(0, 𝟙)`. -/
theorem isTensorZeroDivisor_tensorUnit_zero (hC : ¬ IsZero (𝟙_ C)) (hD : ¬ IsZero (𝟙_ D)) :
    IsTensorZeroDivisor (𝟙_ C, (0 : D)) := by
  apply isTensorZeroDivisor_iff.mpr
  exact ⟨fun h ↦ hC ((Prod.isZero_iff _).mp h).1, ((0 : C), 𝟙_ D),
    fun h ↦ hD ((Prod.isZero_iff _).mp h).2,
    (Prod.isZero_iff _).mpr ⟨(isZero_zero C).of_iso (λ_ _), (isZero_zero D).of_iso (ρ_ _)⟩⟩

/-- A product has no tensor zero-divisors precisely when neither factor has any and
at least one tensor unit is zero. -/
theorem noTensorZeroDivisors_prod_iff :
    NoTensorZeroDivisors (C × D) ↔
      NoTensorZeroDivisors C ∧ NoTensorZeroDivisors D ∧
        (IsZero (𝟙_ C) ∨ IsZero (𝟙_ D)) := by
  constructor
  · intro h
    have hp := noTensorZeroDivisors_iff.mp h
    refine ⟨noTensorZeroDivisors_iff.mpr ?_, noTensorZeroDivisors_iff.mpr ?_, ?_⟩
    · intro X Y hxy
      exact (hp (X, 𝟙_ D) (Y, 0)
        ((Prod.isZero_iff _).mpr ⟨hxy, (isZero_zero D).of_iso (λ_ _)⟩)).imp
          (fun hz ↦ ((Prod.isZero_iff _).mp hz).1) (fun hz ↦ ((Prod.isZero_iff _).mp hz).1)
    · intro X Y hxy
      exact (hp (𝟙_ C, X) (0, Y)
        ((Prod.isZero_iff _).mpr ⟨(isZero_zero C).of_iso (λ_ _), hxy⟩)).imp
          (fun hz ↦ ((Prod.isZero_iff _).mp hz).2) (fun hz ↦ ((Prod.isZero_iff _).mp hz).2)
    · by_contra! hn
      exact noTensorZeroDivisors_def.mp h _ (isTensorZeroDivisor_tensorUnit_zero hn.1 hn.2)
  · rintro ⟨hC, hD, hu⟩
    apply noTensorZeroDivisors_iff.mpr
    rintro ⟨X, Y⟩ ⟨Z, W⟩ h
    obtain ⟨hx, hy⟩ : IsZero (X ⊗ Z) ∧ IsZero (Y ⊗ W) := (Prod.isZero_iff _).mp h
    rw [Prod.isZero_iff, Prod.isZero_iff]
    rcases hu with hu | hu
    · obtain ⟨hX, hZ⟩ := hu.isZero_and_isZero_of_tensorUnit_of_tensorObj hx
      exact (noTensorZeroDivisors_iff.mp hD Y W hy).imp (And.intro hX) (And.intro hZ)
    · obtain ⟨hY, hW⟩ := hu.isZero_and_isZero_of_tensorUnit_of_tensorObj hy
      exact (noTensorZeroDivisors_iff.mp hC X Z hx).imp
        (fun a ↦ ⟨a, hY⟩) (fun a ↦ ⟨a, hW⟩)

end TauCeti
