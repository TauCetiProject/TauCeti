/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Products of multi-index factorials

Incrementing one coordinate of a finitely supported exponent vector changes only
the factorial at that coordinate. The product of these factorials is nonzero in characteristic
zero.
It is positive in a nontrivial ordered semiring. Multiplied by the multinomial coefficient of
the exponent vector, it is the factorial of the total degree. Hence incrementing one coordinate
multiplies the multinomial coefficient by the new total degree divided by the new coordinate.
-/

public section

namespace Finsupp

/-- Increasing one exponent multiplies the product of factorials by that exponent plus one. -/
theorem prod_factorial_add_single {σ R : Type*} [CommSemiring R]
    (d : σ →₀ ℕ) (i : σ) :
    ((d + Finsupp.single i 1).prod fun _ n ↦ (n.factorial : R)) =
      ((d i : R) + 1) * d.prod fun _ n ↦ (n.factorial : R) := by
  classical
  let weight : σ → ℕ → R := fun _ n ↦ n.factorial
  have hzero : ∀ j, weight j 0 = 1 := by simp [weight]
  calc
    (d + Finsupp.single i 1).prod weight =
        weight i ((d + Finsupp.single i 1 : σ →₀ ℕ) i) *
          ((d + Finsupp.single i 1).erase i).prod weight :=
      (Finsupp.mul_prod_erase' _ i _ hzero).symm
    _ = ((d i : R) + 1) * (weight i (d i) * (d.erase i).prod weight) := by
      simp [weight, add_apply, Finsupp.erase_add, Nat.factorial_succ, mul_assoc]
    _ = ((d i : R) + 1) * d.prod weight := by
      rw [Finsupp.mul_prod_erase' d i weight hzero]

/-- The product of the coordinate factorials is nonzero in a characteristic-zero semiring. -/
theorem prod_factorial_ne_zero {σ R : Type*} [CommSemiring R] [CharZero R] (d : σ →₀ ℕ) :
    (d.prod fun _ n ↦ (n.factorial : R)) ≠ 0 := by
  rw [Finsupp.prod, ← Nat.cast_prod, Nat.cast_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _

/-- The product of the coordinate factorials is positive in a nontrivial ordered semiring. -/
theorem prod_factorial_pos {σ R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] [Nontrivial R] (d : σ →₀ ℕ) :
    0 < d.prod fun _ n ↦ (n.factorial : R) := by
  rw [Finsupp.prod, ← Nat.cast_prod]
  exact Nat.cast_pos.2 (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)

/-- The product of the coordinate factorials times the multinomial coefficient is the factorial
of the total degree. -/
theorem prod_factorial_mul_multinomial {σ R : Type*} [CommSemiring R] (d : σ →₀ ℕ) :
    (d.prod fun _ n ↦ (n.factorial : R)) * d.multinomial = (d.degree.factorial : R) := by
  rw [Finsupp.prod, multinomial_eq, degree_apply, ← Nat.multinomial_spec, Nat.cast_mul,
    Nat.cast_prod]

/-- Increasing one exponent changes the multinomial coefficient by the quotient of the new total
degree by the new exponent. -/
theorem multinomial_add_single_mul {σ : Type*} (d : σ →₀ ℕ) (i : σ) :
    (d + Finsupp.single i 1).multinomial * (d i + 1) = (d.degree + 1) * d.multinomial := by
  refine Nat.eq_of_mul_eq_mul_left (prod_factorial_pos (R := ℕ) d) ?_
  have h := prod_factorial_mul_multinomial (R := ℕ) (d + Finsupp.single i 1)
  rw [prod_factorial_add_single, map_add, degree_single, Nat.factorial_succ] at h
  have h' := prod_factorial_mul_multinomial (R := ℕ) d
  simp only [Nat.cast_id] at h h' ⊢
  rw [mul_left_comm _ (d.degree + 1), h', ← h]
  ac_rfl

end Finsupp
