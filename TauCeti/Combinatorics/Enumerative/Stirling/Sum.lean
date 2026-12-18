/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Stirling.Basic

/-!
# A finite Stirling-number summation identity

This file records the weighted finite-sum recurrence used to pass between Euler iterates and
ordinary derivatives. The identity holds over every commutative semiring.
-/

public section

open scoped BigOperators

namespace Nat

/-- A finite weighted sum realizes the Stirling-number recurrence over a commutative semiring. -/
lemma sum_stirlingSecond_mul_add_shift {R : Type*} [CommSemiring R] (g : ℕ → R) (j : ℕ) :
    (∑ l ∈ Finset.range (j + 1), (stirlingSecond j l : R) * ((l : R) * g l + g (l + 1))) =
      ∑ l ∈ Finset.range (j + 2), (stirlingSecond (j + 1) l : R) * g l := by
  have hshift :
      (∑ l ∈ Finset.range (j + 1), (stirlingSecond j l : R) * (l : R) * g l) =
        ∑ l ∈ Finset.range (j + 1),
          ((l + 1 : ℕ) : R) * (stirlingSecond j (l + 1) : R) * g (l + 1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero,
      stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self j)]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hrhs :
      (∑ l ∈ Finset.range (j + 2), (stirlingSecond (j + 1) l : R) * g l) =
        ∑ l ∈ Finset.range (j + 1),
          (stirlingSecond (j + 1) (l + 1) : R) * g (l + 1) := by
    rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_range_succ']
    simp only [stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
  rw [hrhs]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hfirst :
      (∑ x ∈ Finset.range (j + 1), (stirlingSecond j x : R) * ((x : R) * g x)) =
        ∑ x ∈ Finset.range (j + 1),
          ((x + 1 : ℕ) : R) * (stirlingSecond j (x + 1) : R) * g (x + 1) := by
    rw [← hshift]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hfirst]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [stirlingSecond_succ_succ]
  push_cast
  ring

end Nat
