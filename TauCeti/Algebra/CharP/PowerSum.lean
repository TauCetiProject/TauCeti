/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.GroupTheory.OrderOfElement

/-!
# Power sums over a finite ring of exponential characteristic `p`

Let `R` be a finite commutative ring with `q` elements and exponential characteristic `p`, and let
`a : R → R` be a map. The power sums `∑ c, a c ^ t` with `p ∣ t` are `p`-th powers of earlier
power sums, so it is enough to check the vanishing of the power sums with `p ∤ t`.

## Main statements

* `ExpChar.sum_pow_eq_zero_of_not_dvd`: if `∑ c, a c ^ t = 0` for `1 ≤ t ≤ q - 2` with `p ∤ t`,
  then `∑ c, a c ^ t = 0` for `t < q - 1`.
-/

public section

open Finset

namespace ExpChar

/-- Let `R` be a finite commutative ring with `q` elements and exponential characteristic `p`,
and let `a : R → R` be a map with `∑ c, a c ^ t = 0` for `1 ≤ t ≤ q - 2` with `p ∤ t`. Then
`∑ c, a c ^ t = 0` for every `t < q - 1`: the case `t = 0` is `q = 0` in `R`, and
`∑ c, a c ^ (p s) = (∑ c, a c ^ s) ^ p`. -/
theorem sum_pow_eq_zero_of_not_dvd {R : Type*} [CommRing R] [Fintype R] (p : ℕ) [ExpChar R p]
    {a : R → R} (h : ∀ t, 1 ≤ t → t ≤ Fintype.card R - 2 → ¬ p ∣ t → ∑ c, a c ^ t = 0) :
    ∀ t < Fintype.card R - 1, ∑ c, a c ^ t = 0 := by
  have hp : p.Prime := by
    rcases ‹ExpChar R p› with _ | hp
    · exact (not_finite R).elim
    · exact hp
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp [Nat.cast_card_eq_zero]
    by_cases hdvd : p ∣ t
    · obtain ⟨s, rfl⟩ := hdvd
      have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hs : s < p * s := lt_mul_left hs0 hp.one_lt
      simp_rw [mul_comm p s, pow_mul]
      rw [← sum_pow_char, ih s hs (by omega), zero_pow hp.ne_zero]
    · exact h t ht0 (by omega) hdvd

end ExpChar
