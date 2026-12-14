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
exact divisors of `N` is a product, or a sum, over the powerset of `N.primeFactors`. Mathlib's
`Nat.sum_divisors_filter_squarefree` is the analogue for the squarefree divisors of `N`.

## Main statements

* `TauCeti.Nat.prod_divisors_filter_isExactDivisor`,
  `TauCeti.Nat.sum_divisors_filter_isExactDivisor`: for `N ≠ 0`,
  `∏ d ∈ N.divisors with IsExactDivisor d N, f d =
    ∏ s ∈ N.primeFactors.powerset, f (∏ p ∈ s, p ^ v_p(N))`,
  and the same for sums.
-/

public section

namespace TauCeti

namespace Nat

variable {N : ℕ}

/-- **A product over the exact divisors of `N ≠ 0` is a product over the subsets of
`N.primeFactors`**: the subset `s` gives the exact divisor `prodPrimePow N s`. -/
@[to_additive /-- **A sum over the exact divisors of `N ≠ 0` is a sum over the subsets of
`N.primeFactors`**: the subset `s` gives the exact divisor `prodPrimePow N s`. -/]
theorem prod_divisors_filter_isExactDivisor {M : Type*} [CommMonoid M] (hN : N ≠ 0)
    (f : ℕ → M) :
    ∏ d ∈ N.divisors with IsExactDivisor d N, f d =
      ∏ s ∈ N.primeFactors.powerset, f (prodPrimePow N s) := by
  let e : {d // d ∈ N.divisors.filter (IsExactDivisor · N)} ≃ ExactDivisor N :=
    { toFun d := ⟨d.val, (Finset.mem_filter.mp d.property).2⟩
      invFun Q := ⟨Q.val, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Q.property.dvd, hN⟩, Q.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort N.primeFactors.powerset]
  refine (Fintype.prod_equiv ((e.trans (ExactDivisor.primeFactorsEquiv N)).trans
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm)).symm _ _ fun s ↦ ?_).symm
  exact congrArg f
    (ExactDivisor.val_primeFactorsEquiv_symm ⟨s.val, Finset.mem_powerset.mp s.property⟩).symm

end Nat

end TauCeti
