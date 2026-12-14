/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# The unordered interval as the sublevel set of a product of differences

In a linearly ordered ring, `(x - a)(x - b) ≤ 0` exactly when `x` lies in the unordered closed
interval `Set.uIcc a b` (`TauCeti.sub_mul_sub_nonpos_iff_mem_uIcc`). This is the form of
Mathlib's `sub_mul_sub_nonpos_iff` that needs no comparison between `a` and `b`.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {a b x : R}

/-- `(x - a)(x - b) ≤ 0` exactly when `x` lies between `a` and `b`, in either order. -/
theorem sub_mul_sub_nonpos_iff_mem_uIcc : (x - a) * (x - b) ≤ 0 ↔ x ∈ Set.uIcc a b := by
  rw [mul_nonpos_iff, Set.mem_uIcc, sub_nonneg, sub_nonpos, sub_nonpos, sub_nonneg,
    and_comm (a := x ≤ a)]

end TauCeti
