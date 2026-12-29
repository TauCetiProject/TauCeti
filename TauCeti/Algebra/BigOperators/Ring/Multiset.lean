/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
# Weighted sums over a multiset

`Multiset.sum_map_mul_sub` expands a weighted sum of differences by factoring out the
common subtrahend. The ring need not have an order, a unit or associative multiplication.
-/

public section

namespace Multiset

variable {ι R : Type*} [NonUnitalNonAssocRing R]

/-- Expanding `∑_{x ∈ s} f x * (g x - b)`. -/
theorem sum_map_mul_sub (s : Multiset ι) (f g : ι → R) (b : R) :
    (s.map fun x ↦ f x * (g x - b)).sum = (s.map fun x ↦ f x * g x).sum - (s.map f).sum * b := by
  simp_rw [mul_sub]
  rw [sum_map_sub, sum_map_mul_right]

end Multiset
