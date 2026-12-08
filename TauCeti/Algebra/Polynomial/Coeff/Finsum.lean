/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.Monic

/-!
# Coefficients of sums of powers of `X` over a set

A generating polynomial `∑ᶠ a ∈ s, X ^ n(a)` records, in its coefficient of `X ^ k`, the number of
indices `a ∈ s` with `n(a) = k`. This file records this for exponents given as nonnegative
integers `n(a) = (f a).toNat`, the form taken by weighted counts whose weights are integer-valued
functions known to be nonnegative on the counted set.

## Main results

* `Polynomial.coeff_finsum_mem_X_pow_toNat`: for a finite set `s` on which `f` is nonnegative, the
  coefficient of `X ^ k` in `∑ᶠ a ∈ s, X ^ (f a).toNat` is the number of `a ∈ s` with `f a = k`.
* `Polynomial.finsum_mem_X_pow_eq_zero_of_infinite`: over an infinite set the sum is `0`, by the
  convention of `finsum`.
-/

public section

namespace Polynomial

variable {R α : Type*} [Semiring R] {s : Set α}

/-- The coefficient of `X ^ k` in the sum of `X ^ (f a).toNat` over a finite set `s` on which `f`
is nonnegative is the number of `a ∈ s` with `f a = k`. -/
theorem coeff_finsum_mem_X_pow_toNat (hs : s.Finite) (f : α → ℤ) (hf : ∀ a ∈ s, 0 ≤ f a)
    (k : ℕ) : (∑ᶠ a ∈ s, (X : R[X]) ^ (f a).toNat).coeff k = ({a ∈ s | f a = k}.ncard : R) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_boole]
  rw [← Set.ncard_coe_finset]
  congr 2
  ext a
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine and_congr_right fun ha => ?_
  have h := hf a ha
  omega

/-- Over an infinite set the sum of powers of `X` is `0`, by the convention of `finsum`. -/
theorem finsum_mem_X_pow_eq_zero_of_infinite [Nontrivial R] (hs : s.Infinite) (n : α → ℕ) :
    ∑ᶠ a ∈ s, (X : R[X]) ^ n a = 0 :=
  finsum_mem_eq_zero_of_infinite <| by
    rwa [Set.inter_eq_left.mpr fun _ _ => Function.mem_support.mpr (monic_X_pow _).ne_zero]

end Polynomial
