/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-!
# Evaluation lemmas for direct-sum module equivalences

Provides `@[simp]` evaluation lemmas for Mathlib's `DirectSum.linearEquivFunOnFintype`.

## Main results

* `DirectSum.linearEquivFunOnFintype_symm_apply`: componentwise evaluation of the inverse of
  `DirectSum.linearEquivFunOnFintype`.
-/

public section

open scoped DirectSum

namespace DirectSum

/-- Componentwise evaluation of the inverse of `DirectSum.linearEquivFunOnFintype`. -/
@[simp]
theorem linearEquivFunOnFintype_symm_apply (A ι : Type*) {M : ι → Type*}
    [Semiring A] [Fintype ι] [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)]
    (f : ∀ i, M i) (i : ι) :
    (DirectSum.linearEquivFunOnFintype A ι M).symm f i = f i := by
  simpa [DirectSum.linearEquivFunOnFintype_apply] using
    congr_fun ((DirectSum.linearEquivFunOnFintype A ι M).apply_symm_apply f) i

end DirectSum
