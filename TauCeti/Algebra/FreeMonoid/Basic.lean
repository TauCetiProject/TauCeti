/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Powers in the free monoid

The `n`-th power of a word `u` in `FreeMonoid α` is the concatenation of `n` copies of `u`
(`FreeMonoid.toList_pow`).
-/

public section

namespace FreeMonoid

variable {α : Type*}

/-- The underlying list of a power `u ^ n` in the free monoid is `n` copies of `u` concatenated. -/
@[simp]
theorem toList_pow (u : FreeMonoid α) (n : ℕ) :
    (u ^ n).toList = (List.replicate n u.toList).flatten := by
  rw [← List.prod_replicate, toList_prod, List.map_replicate]

end FreeMonoid
