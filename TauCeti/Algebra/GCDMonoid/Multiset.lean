/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.GCDMonoid.Multiset

/-!
# Greatest common divisors and least common multiples of multisets

A prime divides the least common multiple of a multiset exactly when it divides one of its
elements. This extends Mathlib's two-element statement `Prime.dvd_lcm` to multisets.

The greatest common divisor of `k` with the product of a multiset divides the product of the
greatest common divisors of `k` with its elements. This extends Mathlib's two-factor statement
`gcd_mul_dvd_mul_gcd` to multisets.

## Main results

* `Prime.dvd_multisetLcm_iff`: `p ∣ s.lcm` if and only if `p ∣ a` for some `a ∈ s`.
* `gcd_multisetProd_dvd_prod_map_gcd`: `gcd k s.prod ∣ (s.map (gcd k)).prod`.

The gcd statement is adapted from B. Braams, `lean-POLY`,
`POLY/FactorizationAlgorithms/Basic.lean` (<https://github.com/bjbraams/lean-POLY>), where it is
stated for products over a `Finset`.
-/

public section

/-- The greatest common divisor of `k` with the product of a multiset divides the product of the
greatest common divisors of `k` with its elements. -/
theorem gcd_multisetProd_dvd_prod_map_gcd {α : Type*} [CommMonoidWithZero α] [GCDMonoid α]
    (k : α) (s : Multiset α) : gcd k s.prod ∣ (s.map (gcd k)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact (gcd_mul_dvd_mul_gcd k a s.prod).trans (mul_dvd_mul_left _ ih)

namespace Prime

variable {α : Type*} [CommMonoidWithZero α] [NormalizedGCDMonoid α] {p : α}

/-- A prime divides the least common multiple of a multiset if and only if it divides one of
its elements. -/
theorem dvd_multisetLcm_iff (hp : Prime p) {s : Multiset α} : p ∣ s.lcm ↔ ∃ a ∈ s, p ∣ a := by
  induction s using Multiset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | cons a s ih => simp [hp.dvd_lcm, ih]

end Prime
