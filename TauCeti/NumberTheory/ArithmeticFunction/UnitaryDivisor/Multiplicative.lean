/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.UnitaryDivisor
import TauCeti.NumberTheory.ArithmeticFunction.Defs
import TauCeti.Data.Nat.ExactDivisor.Powerset

/-!
# Multiplicativity of the unitary divisor sum

The unitary divisor sum `σ*(n) = ∑_{d ∣ n, gcd(d, n / d) = 1} d` (`TauCeti.unitaryDivisorSum`)
is, for `n ≠ 0`, a product over the prime factors of `n`: each maximal prime power `p ^ a` of `n`
contributes the factor `p ^ a + 1`. So `σ*` is multiplicative.

## Main statements

* `TauCeti.unitaryDivisorSum_eq_prod`: for `n ≠ 0`,
  `σ*(n) = ∏ p ∈ n.primeFactors, (p ^ v_p(n) + 1)`.
* `TauCeti.isMultiplicative_unitaryDivisorSum`: `σ*` is a multiplicative arithmetic function.
-/

public section

namespace TauCeti

/-- **The product formula for the unitary divisor sum**: for `n ≠ 0`,
`σ*(n) = ∏ p ∈ n.primeFactors, (p ^ v_p(n) + 1)`. -/
theorem unitaryDivisorSum_eq_prod {n : ℕ} (hn : n ≠ 0) :
    unitaryDivisorSum n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  rw [unitaryDivisorSum_eq_sum_isExactDivisor, Nat.sum_divisors_filter_isExactDivisor hn,
    Finset.prod_add_one]
  simp only [Nat.prodPrimePow_def]

/-- **The unitary divisor sum is multiplicative**: `σ*(m n) = σ*(m) σ*(n)` for coprime `m`
and `n`. -/
@[arith_mult]
theorem isMultiplicative_unitaryDivisorSum : unitaryDivisorSum.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.of_factorization_prod (fun p a ↦ p ^ a + 1) fun n hn ↦ by
    rw [unitaryDivisorSum_eq_prod hn, Nat.prod_factorization_eq_prod_primeFactors]

end TauCeti
