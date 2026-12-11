/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Order
public import TauCeti.Algebra.Polynomial.Reverse

/-!
# The order of a reciprocal polynomial

Over a ring without zero divisors, reversing a polynomial with nonzero constant term
preserves its order (Lidl and Niederreiter, *Finite Fields*, Theorem 3.13).
-/

public section

namespace Polynomial

variable {R : Type*}

/-- Reversing twice recovers a polynomial with nonzero constant coefficient. -/
@[simp] theorem reverse_reverse_of_coeff_zero_ne_zero [Semiring R] {f : R[X]} (h : f.coeff 0 ≠ 0) :
    f.reverse.reverse = f := by
  rw [reverse, reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr h), Nat.sub_zero,
    reverse, reflect_reflect]

/-- Over a ring without zero divisors, a polynomial with nonzero constant coefficient
has the same order as its reciprocal. -/
theorem order_reverse [Ring R] [NoZeroDivisors R] {f : R[X]} (h : f.coeff 0 ≠ 0) :
    f.reverse.order = f.order := by
  apply Nat.dvd_right_iff_eq.mp
  intro n
  rw [← dvd_X_pow_sub_one_iff_order_dvd, ← dvd_X_pow_sub_one_iff_order_dvd]
  have aux (g : R[X]) (hg : g ∣ X ^ n - 1) : g.reverse ∣ X ^ n - 1 := by
    obtain ⟨p, hp⟩ := hg
    have he : (X ^ n - 1 : R[X]).reverse = -(X ^ n - 1) := by
      simpa [neg_sub] using reverse_X_pow_sub_C n (1 : R)
    rw [← dvd_neg, ← he, hp, reverse_mul_of_domain]
    exact dvd_mul_right _ _
  exact ⟨fun hd ↦ reverse_reverse_of_coeff_zero_ne_zero h ▸ aux _ hd, aux _⟩

end Polynomial
