/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Splitting of `X ^ n - r ^ n`

The polynomial `X ^ n - r ^ n` splits as soon as `X ^ n - 1` does: scaling the roots in a
factorization of `X ^ n - 1` into linear factors `X - ζᵢ` by `r` gives the factorization of
`X ^ n - r ^ n` into the factors `X - r ζᵢ`. This does not ask for a primitive `n`-th root of unity,
so it applies to every `n` over every commutative ring. The polynomial `X ^ n - 1` splits in
particular if all polynomials of degree less than `n` do, since it is divisible by `X - 1`.

## Main results

* `Polynomial.splits_X_pow_sub_one_of_forall_natDegree_lt`: `X ^ n - 1` splits if all polynomials
  of degree less than `n` split.
* `Polynomial.Splits.X_pow_sub_C_pow`: `X ^ n - r ^ n` splits if `X ^ n - 1` does.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- If all polynomials of degree less than `n` split, then so does `X ^ n - 1`. -/
theorem splits_X_pow_sub_one_of_forall_natDegree_lt
    (h : ∀ f : R[X], f.natDegree < n → f.Splits) : (X ^ n - 1 : R[X]).Splits := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (X ^ n - 1 : R[X]) 0]
    exact .zero
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← mul_divByMonic_eq_iff_isRoot.2 (show (X ^ n - 1 : R[X]).IsRoot 1 by simp)]
  refine (Splits.X_sub_C 1).mul (h _ ?_)
  rw [natDegree_divByMonic _ (monic_X_sub_C 1), ← C_1, natDegree_X_pow_sub_C, natDegree_X_sub_C]
  omega

/-- If `X ^ n - 1` splits, then so does `X ^ n - r ^ n`. -/
theorem Splits.X_pow_sub_C_pow (h : (X ^ n - 1 : R[X]).Splits) (r : R) :
    (X ^ n - C (r ^ n)).Splits := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (X ^ n - C (r ^ n) : R[X]) 0]
    exact .zero
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  convert h.scaleRoots r using 1
  ext i
  rw [coeff_scaleRoots, ← C_1, natDegree_X_pow_sub_C, coeff_sub, coeff_sub, coeff_X_pow, coeff_C,
    coeff_C]
  split_ifs <;> simp_all [eq_comm]

end Polynomial
