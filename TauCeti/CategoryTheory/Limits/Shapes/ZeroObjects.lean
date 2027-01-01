/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Isomorphisms between zero objects, and zero objects of product categories

Mathlib's `CategoryTheory.Limits.IsZero.iso` is an isomorphism between any two zero objects. It is
the only one (`CategoryTheory.Limits.IsZero.nonempty_unique_iso`). So the zero objects of a category
form a contractible groupoid, which counts as one object with one automorphism.

A family of zero objects is a zero object of the product category
(`CategoryTheory.Limits.IsZero.pi`). This is the analogue for families of Mathlib's
`CategoryTheory.Functor.isZero`.
-/

public section

namespace CategoryTheory.Limits.IsZero

/-- Two zero objects are isomorphic in exactly one way. -/
theorem nonempty_unique_iso {C : Type*} [Category* C] {X Y : C} (hX : IsZero X) (hY : IsZero Y) :
    Nonempty (Unique (X ≅ Y)) :=
  ⟨⟨⟨hX.iso hY⟩, fun _ ↦ Iso.ext (hX.eq_of_src _ _)⟩⟩

/-- A family of zero objects is a zero object of the product category. -/
theorem pi {ι : Type*} {C : ι → Type*} [∀ i, Category* (C i)] {X : ∀ i, C i}
    (hX : ∀ i, IsZero (X i)) : IsZero X where
  unique_to Y := ⟨⟨⟨fun i ↦ (hX i).to_ (Y i)⟩, fun _ ↦ funext fun i ↦ (hX i).eq_of_src _ _⟩⟩
  unique_from Y := ⟨⟨⟨fun i ↦ (hX i).from_ (Y i)⟩, fun _ ↦ funext fun i ↦ (hX i).eq_of_tgt _ _⟩⟩

end CategoryTheory.Limits.IsZero

namespace CategoryTheory.Pi

open Limits ZeroObject

variable {ι : Type*} {C : ι → Type*} [∀ i, Category* (C i)]

/-- Products of categories with zero objects have a zero object, even for an empty product. -/
instance hasZeroObject [∀ i, HasZeroObject (C i)] : HasZeroObject (∀ i, C i) :=
  (IsZero.pi (C := C) (X := fun _ ↦ 0) fun i ↦ isZero_zero (C i)).hasZeroObject

end CategoryTheory.Pi
