/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Sub.Basic

/-!
# Truncated subtraction and infima

In a canonically ordered additive commutative monoid, subtracting an element disjoint
from the minuend leaves the minuend unchanged.
-/

public section

namespace TauCeti

/-- If the infimum of two elements is zero, subtracting the second leaves the first unchanged. -/
theorem tsub_eq_left_of_inf_eq_zero {M : Type*} [AddCommMonoid M] [SemilatticeInf M]
    [CanonicallyOrderedAdd M] [Sub M] [OrderedSub M] {a b : M} (h : a ⊓ b = 0) : a - b = a := by
  refine le_antisymm tsub_le_self ?_
  have hle : a - (a - b) ≤ a ⊓ b := le_inf tsub_le_self tsub_tsub_le
  simpa only [h, nonpos_iff_eq_zero, tsub_eq_zero_iff_le] using hle

end TauCeti
