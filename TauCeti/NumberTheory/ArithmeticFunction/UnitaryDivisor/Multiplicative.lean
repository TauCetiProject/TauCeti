/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.UnitaryDivisor
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Data.Nat.ExactDivisor.Powerset

/-!
# Multiplicativity of the unitary divisor sum

The unitary divisor sum `σ*(n) = ∑_{d ∣ n, gcd(d, n / d) = 1} d` (`TauCeti.unitaryDivisorSum`)
is a product over the prime factors of `n`: each maximal prime power `p ^ a` of `n` contributes
the factor `p ^ a + 1`. So `σ*` is multiplicative.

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
theorem isMultiplicative_unitaryDivisorSum : unitaryDivisorSum.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨unitaryDivisorSum_one, fun {m n} hm hn hmn ↦ ?_⟩
  have hprod (k : ℕ) (hk : k ≠ 0) :
      unitaryDivisorSum k = k.factorization.prod fun p a ↦ p ^ a + 1 := by
    rw [unitaryDivisorSum_eq_prod hk, Nat.prod_factorization_eq_prod_primeFactors]
  rw [hprod _ (mul_ne_zero hm hn), hprod m hm, hprod n hn, Nat.factorization_mul_of_coprime hmn]
  refine Finsupp.prod_add_index_of_disjoint ?_ _
  rw [Nat.support_factorization, Nat.support_factorization]
  exact hmn.disjoint_primeFactors

end TauCeti
