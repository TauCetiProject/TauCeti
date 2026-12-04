/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Multiplicities of primes in multinomial coefficients

Successively choosing the parts of a multinomial coefficient lets us apply the binomial
multiplicity bound from Kummer's theorem to each choice. The resulting size bound is useful
for clearing multinomial denominators in a local ring.

The product of the factorials of the parts divides the factorial of their sum `N`, so it is at
most `N ^ N` (`Nat.prod_factorial_le_sum_pow_sum`).
-/

public section

namespace Finset

/-- The multiplicity of `p` in a multinomial coefficient for `s.card` parts is bounded by
`s.card - 1` times the base-`p` logarithm of the sum of the parts. -/
theorem factorization_multinomial_le_mul_log {ι : Type*} (s : Finset ι) (a : ι → ℕ) (p : ℕ) :
    (Nat.multinomial s a).factorization p ≤ (s.card - 1) * Nat.log p (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hcard : 1 ≤ s.card := hs.card_pos
    rw [Nat.multinomial_cons hi, Nat.factorization_mul
      (Nat.choose_pos (Nat.le_add_right _ _)).ne' (Nat.multinomial_pos s a).ne', Finsupp.add_apply,
      sum_cons, card_cons, Nat.add_sub_cancel]
    calc
      _ ≤ Nat.log p (a i + ∑ j ∈ s, a j) + (s.card - 1) * Nat.log p (a i + ∑ j ∈ s, a j) :=
        add_le_add Nat.factorization_choose_le_log
          (ih.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.le_add_left _ _))))
      _ = _ := by rw [← one_add_mul, Nat.add_comm 1, Nat.sub_add_cancel hcard]

end Finset

namespace Nat

/-- The product of the factorials of the parts is at most `N ^ N`, where `N` is the sum of the
parts: it divides `N !`, the quotient being the multinomial coefficient. -/
theorem prod_factorial_le_sum_pow_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∏ i ∈ s, (a i).factorial ≤ (∑ i ∈ s, a i) ^ ∑ i ∈ s, a i :=
  (le_of_dvd (factorial_pos _) (prod_factorial_dvd_factorial_sum s a)).trans (factorial_le_pow _)

end Nat
