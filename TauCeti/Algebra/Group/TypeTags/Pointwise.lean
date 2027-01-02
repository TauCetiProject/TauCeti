/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Pointwise
import Mathlib.Logic.Equiv.Set

/-!
# Powers of sets and the type tag `Multiplicative`

Mathlib's `Multiplicative.toAdd_image_nsmul` computes the image of a power of a set under
`Multiplicative.toAdd`. This file gives the same identity for the preimage under
`Multiplicative.ofAdd` (`Multiplicative.ofAdd_preimage_pow`).
-/

public section

open scoped Pointwise

namespace Multiplicative

variable {M : Type*} [AddMonoid M]

/-- The preimage of the power `s ^ n` under `Multiplicative.ofAdd` is the `n`-fold sum of the
preimage of `s`. -/
@[simp]
theorem ofAdd_preimage_pow (s : Set (Multiplicative M)) (n : ℕ) :
    ofAdd ⁻¹' (s ^ n) = n • (ofAdd ⁻¹' s) := by
  have h (t : Set (Multiplicative M)) : ofAdd ⁻¹' t = toAdd '' t :=
    (toAdd.image_eq_preimage_symm t).symm
  rw [h, h, toAdd_image_nsmul]

end Multiplicative
