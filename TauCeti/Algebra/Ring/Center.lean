/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Center

/-!
# Differences of central elements

The center of a ring is closed under subtraction (`Set.sub_mem_center`), complementing Mathlib's
`Set.add_mem_center` and `Set.neg_mem_center`.
-/

public section

namespace Set

variable {M : Type*} [NonUnitalNonAssocRing M]

/-- A difference of central elements is central. -/
@[simp]
theorem sub_mem_center {a b : M} (ha : a ∈ Set.center M) (hb : b ∈ Set.center M) :
    a - b ∈ Set.center M := by
  rw [sub_eq_add_neg]
  exact add_mem_center ha (neg_mem_center hb)

end Set
