/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Hom.Lattice

/-!
# Order comparisons under an injective lattice homomorphism

An injective lattice homomorphism is an order embedding. This file states this as comparisons of the
values of the homomorphism itself.

## Main results

* `LatticeHom.apply_le_apply_iff_of_injective`: `f a ≤ f b` exactly when `a ≤ b`.
* `LatticeHom.apply_lt_apply_iff_of_injective`: `f a < f b` exactly when `a < b`.
-/

public section

namespace LatticeHom

variable {α β : Type*} [Lattice α] [Lattice β] {f : LatticeHom α β} {a b : α}

/-- An injective lattice homomorphism reflects and preserves `≤`. -/
theorem apply_le_apply_iff_of_injective (hf : Function.Injective f) : f a ≤ f b ↔ a ≤ b := by
  rw [← orderEmbeddingOfInjective_apply f hf a, ← orderEmbeddingOfInjective_apply f hf b,
    OrderEmbedding.le_iff_le]

/-- An injective lattice homomorphism reflects and preserves `<`. -/
theorem apply_lt_apply_iff_of_injective (hf : Function.Injective f) : f a < f b ↔ a < b := by
  rw [← orderEmbeddingOfInjective_apply f hf a, ← orderEmbeddingOfInjective_apply f hf b,
    OrderEmbedding.lt_iff_lt]

end LatticeHom
