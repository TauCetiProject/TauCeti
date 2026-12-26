/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Prod
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal

/-!
# The kernel of the first projection as a principal thick tensor ideal

In a product, tensoring the second unit summand by pairs of the form `(𝟙_ C, Y)` recovers
every object of the second factor up to isomorphism. Conversely, closure under tensoring
can only stay inside the second factor if left tensoring in the first factor preserves zero.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory
open scoped ZeroObject

variable (C D : Type*) [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [MonoidalCategory C] [MonoidalCategory D]

/-- The first projection has a thick tensor ideal as kernel whenever left tensoring
preserves zero morphisms in the first factor. -/
instance [∀ X : C, (tensorLeft X).PreservesZeroMorphisms] :
    (Prod.fst C D).kernel.IsThickTensorIdeal :=
  .mk' _ fun X _ h ↦ (tensorLeft X.1).map_isZero h

/-- The second unit summand generates the kernel of the first projection precisely when
left tensoring in the first factor preserves zero morphisms. -/
theorem thickTensorIdealClosure_singleton_zero_unit_eq_kernel_fst_iff :
    (singleton ((0 : C), 𝟙_ D)).thickTensorIdealClosure = (Prod.fst C D).kernel ↔
      ∀ X : C, (tensorLeft X).PreservesZeroMorphisms := by
  let P := (singleton ((0 : C), 𝟙_ D)).thickTensorIdealClosure
  have h : P (0, 𝟙_ D) := le_thickTensorIdealClosure _ _ ((singleton_iff _ _).mpr rfl)
  constructor
  · intro he X
    have hz : IsZero (X ⊗ (0 : C)) := by
      have ht : P ((X, 𝟙_ D) ⊗ ((0 : C), 𝟙_ D)) :=
        prop_tensor_of_tensorLE_top (X, 𝟙_ D) h
      unfold P at ht
      rw [he] at ht
      exact ht
    exact Functor.preservesZeroMorphisms_of_map_zero_object (hz.iso (isZero_zero C))
  · intro hzero
    apply le_antisymm
    · exact (thickTensorIdealClosure_le_iff _).mpr (singleton_le_iff.mpr (isZero_zero C))
    · rintro ⟨X, Y⟩ (hX : IsZero X)
      exact P.prop_of_iso (((λ_ (0 : C)) ≪≫ (isZero_zero C).iso hX).prod (ρ_ Y))
        (prop_tensor_of_tensorLE_top (𝟙_ C, Y) h)

end CategoryTheory.ObjectProperty
