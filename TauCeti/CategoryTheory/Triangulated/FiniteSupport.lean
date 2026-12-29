/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.FiniteSupport
public import TauCeti.CategoryTheory.Triangulated.VerdierLocalization
import Mathlib.Order.Filter.Cofinite

/-!
# Finite support for triangulated functors

For a family of triangulated functors, the objects with finite support form a triangulated
subcategory. Membership means that the object belongs to the kernel of almost every functor
for the cofinite filter.

## References

* The triangulated structure on functor kernels uses the instance for zero objects in
  `TauCeti.CategoryTheory.Triangulated.VerdierLocalization`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated ZeroObject

universe v u

variable {ι : Type*} {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : ι → Type*} [∀ i, Category* (D i)] [∀ i, HasZeroObject (D i)] [∀ i, Preadditive (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ i, ∀ n : ℤ, (shiftFunctor (D i) n).Additive]
  [∀ i, Pretriangulated (D i)]
  (F : ∀ i, C ⥤ D i) [∀ i, (F i).CommShift ℤ] [∀ i, (F i).IsTriangulated]

/-- For triangulated functors, the objects with finite support form a triangulated subcategory.
Thus `triangEnvelope_le_iff` tests finite support on generators of a thick subcategory. -/
instance : (finiteSupport F).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, by
    rw [finiteSupport_iff, ← Filter.eventually_cofinite]
    exact Filter.Eventually.of_forall fun i ↦ (F i).kernel.prop_zero⟩
  isStableUnderShiftBy n :=
    { le_shift := fun X hX ↦ finiteSupport_of_forall_isZero hX fun i ↦
        (F i).kernel.le_shift n X }
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    rw [finiteSupport_iff, ← Filter.eventually_cofinite] at h₁ h₃ ⊢
    exact (h₁.and h₃).mono fun i h ↦ (F i).kernel.ext_of_isTriangulatedClosed₂ T hT h.1 h.2

end CategoryTheory.ObjectProperty
