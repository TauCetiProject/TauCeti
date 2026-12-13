/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.ExactDivisor

/-!
# Products over exact divisors as products over sets of primes

The exact divisors of `N ≠ 0` are the products `∏ p ∈ s, p ^ v_p(N)` for the subsets `s` of
`N.primeFactors` (`TauCeti.Nat.ExactDivisor.primeFactorsEquiv`). So a product, or a sum, over the
exact divisors of `N` is a product, or a sum, over the powerset of `N.primeFactors`.

## Main statements

* `TauCeti.Nat.prodPrimePow_def`: `prodPrimePow N s = ∏ p ∈ s, p ^ v_p(N)`.
* `TauCeti.Nat.prod_divisors_filter_isExactDivisor`,
  `TauCeti.Nat.sum_divisors_filter_isExactDivisor`: for `N ≠ 0`,
  `∏ d ∈ N.divisors with d ∥ N, f d = ∏ s ∈ N.primeFactors.powerset, f (∏ p ∈ s, p ^ v_p(N))`,
  and the same for sums.
-/

public section

namespace TauCeti

namespace Nat

variable {N : ℕ}

/-- `prodPrimePow N s` is the product `∏ p ∈ s, p ^ v_p(N)` of the maximal prime powers of `N`
at the members of `s`. -/
theorem prodPrimePow_def {s : Finset ℕ} :
    prodPrimePow N s = ∏ p ∈ s, p ^ N.factorization p := by
  induction s using Finset.induction_on with
  | empty => rw [prodPrimePow_empty, Finset.prod_empty]
  | insert q s hq ih => rw [prodPrimePow_insert hq, Finset.prod_insert hq, ih]

/-- **A product over the exact divisors of `N ≠ 0` is a product over the subsets of
`N.primeFactors`**: the subset `s` gives the exact divisor `prodPrimePow N s`. -/
@[to_additive /-- **A sum over the exact divisors of `N ≠ 0` is a sum over the subsets of
`N.primeFactors`**: the subset `s` gives the exact divisor `prodPrimePow N s`. -/]
theorem prod_divisors_filter_isExactDivisor {M : Type*} [CommMonoid M] (hN : N ≠ 0)
    (f : ℕ → M) :
    ∏ d ∈ N.divisors with IsExactDivisor d N, f d =
      ∏ s ∈ N.primeFactors.powerset, f (prodPrimePow N s) := by
  refine Finset.prod_nbij' (·.primeFactors) (prodPrimePow N) (fun d hd ↦ ?_) (fun s _ ↦ ?_)
    (fun d hd ↦ ?_) (fun s hs ↦ ?_) (fun d hd ↦ ?_)
  · exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hd).2.primeFactors_subset
  · exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨isExactDivisor_prodPrimePow.dvd, hN⟩, isExactDivisor_prodPrimePow⟩
  · exact (Finset.mem_filter.mp hd).2.prodPrimePow_primeFactors
  · exact primeFactors_prodPrimePow.trans (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hs))
  · rw [(Finset.mem_filter.mp hd).2.prodPrimePow_primeFactors]

end Nat

end TauCeti
