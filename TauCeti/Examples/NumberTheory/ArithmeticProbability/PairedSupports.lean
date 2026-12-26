/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.PairedSupports
public import TauCeti.Algebra.Order.Antidiag.Pi

/-!
# Examples of paired supports in the centered prime model

* For `P = {2, 3}` and `r = 2`, the paired multiplicity vector `(2, 2)` contributes
  `4! / 2 ^ 2 · v_2 v_3 = 6 · (1 / 4) (2 / 9) = 1 / 3` to the model fourth moment, which is
  `203 / 432` in total.
* Over a support of two primes, the multiplicity vectors of total `5` with both entries at least
  `2` are `(2, 3)` and `(3, 2)`: there are `(5 - 2 - 1).choose (2 - 1) = 2` of them.
-/

open Finset TauCeti.Probability

-- The paired contribution to the model fourth moment of `P = {2, 3}`.
example : ∑ α ∈ ({2, 3} : Finset ℕ).piAntidiag (2 * 2) with ∀ p ∈ ({2, 3} : Finset ℕ),
      α p = 0 ∨ α p = 2, (Nat.multinomial {2, 3} α : ℝ) * ∏ p ∈ ({2, 3} : Finset ℕ),
        ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) = 1 / 3 := by
  rw [sum_filter_piAntidiag_multinomial_mul_prod_eq_factorial_div_mul_sum_powersetCard,
    show ({2, 3} : Finset ℕ).powersetCard 2 = {{2, 3}} from powersetCard_self _]
  norm_num [Nat.factorial]

-- The multiplicity vectors of total `5` with both entries at least `2` over two primes.
example : #{α ∈ ({2, 3} : Finset ℕ).piAntidiag 5 | ∀ p ∈ ({2, 3} : Finset ℕ), 2 ≤ α p} = 2 := by
  rw [card_filter_piAntidiag_two_le_eq_choose (by simp) (by simp)]
  simp
