/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.Ring

/-!
# The discriminant of a monic quadratic over a unique factorization ring

Let `r` be a root of `f = X² - b X - a` modulo `p`, where `f` has discriminant `b² + 4a`. If `p`
does not divide the discriminant, then `r` is a simple root, that is `p ∤ f'(r) = 2r - b`; this is
`TauCeti.not_dvd_two_mul_add_of_not_dvd_sq_add_four_mul`. This file gives the equivalence, which
needs unique factorization and Dedekind's criterion at `r`.

It sits in a leaf next to `TauCeti.Algebra.QuadraticDiscriminant` rather than in it: that file does
not import squarefree elements or unique factorization.

## Main results

* `TauCeti.dvd_two_mul_sub_iff_dvd_sq_add_four_mul`: in a commutative ring with unique
  factorization, under Dedekind's criterion, the two roots of `X² - b X - a` modulo `p` agree
  exactly when `p` divides the discriminant.
-/

public section

namespace TauCeti

/-- Let `r` be a root of `f = X² - b X - a` modulo `p` in a commutative ring with unique
factorization, and suppose that Dedekind's criterion holds at `r`: no non-unit `q` has both
`q ∣ f'(r) = 2r - b` and `q² ∣ f(r)`. Then `r` and the second root `b - r` agree modulo `p` exactly
when `p` divides the discriminant `b² + 4a`. Indeed `(2r - b)² = b² + 4a + 4 f(r)`, and a common
divisor of the discriminant and `f(r)` is squarefree. -/
theorem dvd_two_mul_sub_iff_dvd_sq_add_four_mul {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {p a b r : R} (hr : p ∣ r ^ 2 - b * r - a)
    (h : ∀ q : R, ¬ IsUnit q → ¬ (q ∣ 2 * r - b ∧ q ^ 2 ∣ r ^ 2 - b * r - a)) :
    p ∣ 2 * r - b ↔ p ∣ b ^ 2 + 4 * a := by
  have hsq : (2 * r - b) ^ 2 = 4 * (r ^ 2 - b * r - a) + (b ^ 2 + 4 * a) := by ring
  rw [← dvd_add_right (b := 4 * (r ^ 2 - b * r - a)) (c := b ^ 2 + 4 * a) (hr.mul_left 4), ← hsq]
  refine ⟨fun hp ↦ dvd_pow hp two_ne_zero, fun hp ↦ ?_⟩
  have hsf : Squarefree p := fun q hq ↦ by
    rw [← sq] at hq
    by_contra hu
    exact h q hu
      ⟨(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp (hq.trans hp), hq.trans hr⟩
  exact hsf.isRadical 2 _ hp

end TauCeti
