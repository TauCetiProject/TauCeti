/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The coefficientwise quotient of an integer polynomial by an integer

For `a ∈ ℤ[X]` and `c ∈ ℤ`, the sum `∑ i ∈ a.support, monomial i (a.coeff i / c)` divides each
coefficient of `a` by `c` (integer division, so `a.coeff n / 0 = 0`).

## Main statements

* `Polynomial.coeff_sum_monomial_coeff_div`: the `n`-th coefficient of this sum is
  `a.coeff n / c`.
-/

public section

open Finset

namespace Polynomial

/-- The `n`-th coefficient of the coefficientwise quotient `∑ i ∈ a.support, monomial i
(a.coeff i / c)` of `a ∈ ℤ[X]` by `c` is `a.coeff n / c`. -/
theorem coeff_sum_monomial_coeff_div (a : ℤ[X]) (c : ℤ) (n : ℕ) :
    (∑ i ∈ a.support, monomial i (a.coeff i / c)).coeff n = a.coeff n / c := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with hn
  · rfl
  · rw [not_not.1 hn, Int.zero_ediv]

end Polynomial
