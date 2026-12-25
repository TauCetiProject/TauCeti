/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Logic.Equiv.Set

/-!
# Pointwise operations and the multiplicative type tag

Mathlib describes the images of pointwise sums and products of sets under
`Multiplicative.ofAdd` and `Multiplicative.toAdd`. This file adds the form for preimages.

## Main results

* `TauCeti.toAdd_preimage_add`: the preimage of `A + B` under `Multiplicative.toAdd` is the product
  of the preimages of `A` and `B`.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- Sums of subsets of `α` correspond to products of subsets of `Multiplicative α`. -/
theorem toAdd_preimage_add {α : Type*} [AddMonoid α] (A B : Set α) :
    Multiplicative.toAdd ⁻¹' (A + B) = Multiplicative.toAdd ⁻¹' A * Multiplicative.toAdd ⁻¹' B := by
  have h (S : Set α) : Multiplicative.toAdd ⁻¹' S = Multiplicative.ofAdd '' S :=
    (Multiplicative.ofAdd.image_eq_preimage_symm S).symm
  rw [h, h, h, Multiplicative.ofAdd_image_setAdd]

end TauCeti
