/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Multiset

/-!
# Prime divisors of the least common multiple of a multiset

A prime divides the least common multiple of a multiset exactly when it divides one of its
elements. This extends Mathlib's two-element statement `Prime.dvd_lcm` to multisets.
-/

public section

namespace Prime

variable {α : Type*} [CommMonoidWithZero α] [NormalizedGCDMonoid α] {p : α}

/-- A prime divides the least common multiple of a multiset if and only if it divides one of
its elements. -/
theorem dvd_multiset_lcm_iff (hp : Prime p) {s : Multiset α} : p ∣ s.lcm ↔ ∃ a ∈ s, p ∣ a := by
  induction s using Multiset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | cons a s ih => simp [hp.dvd_lcm, ih]

end Prime
