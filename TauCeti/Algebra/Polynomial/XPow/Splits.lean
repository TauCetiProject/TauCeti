/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Splitting of `X ^ n - r ^ n`

The polynomial `X ^ n - r ^ n` splits as soon as `X ^ n - 1` does: scaling the roots in a
factorization of `X ^ n - 1` into linear factors `X - ζᵢ` by `r` gives the factorization of
`X ^ n - r ^ n` into the factors `X - r ζᵢ`. This does not ask for a primitive `n`-th root of unity,
so it applies to every `n` over every commutative ring. The polynomial `X ^ n - 1` splits in
particular if all polynomials of degree less than `n` do, since it is divisible by `X - 1`. If `n`
is nonzero in the ring, this gives a primitive `n`-th root of unity.

## Main results

* `Polynomial.splits_X_pow_sub_one_of_forall_natDegree_lt`: `X ^ n - 1` splits if all polynomials
  of degree less than `n` split.
* `Polynomial.exists_isPrimitiveRoot_of_forall_natDegree_lt`: a ring in which `n ≠ 0` then contains
  a primitive `n`-th root of unity.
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

/-- If all polynomials of degree less than `n` split over a commutative ring in which `n` is
nonzero, then the ring contains a primitive `n`-th root of unity. For `n ≥ 2` the splitting of the
polynomials `a X + 1` makes the ring a field. -/
theorem exists_isPrimitiveRoot_of_forall_natDegree_lt [NeZero (n : R)]
    (h : ∀ f : R[X], f.natDegree < n → f.Splits) : ∃ ζ : R, IsPrimitiveRoot ζ n := by
  obtain rfl | hn := (Nat.succ_le_iff.2 (NeZero.pos_of_neZero_natCast R (n := n))).eq_or_lt
  · exact ⟨1, .one⟩
  have : Nontrivial R := ⟨n, 0, NeZero.ne _⟩
  have hR : IsField R := by
    refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
    -- if `r` is a root of `a X + 1`, then `-r` is the inverse of `a`
    obtain ⟨r, hr⟩ := (h (C a * X + C 1) (by rwa [natDegree_linear ha])).exists_eval_eq_zero
      (by rw [degree_linear ha]; exact one_ne_zero)
    have hr : a * r + 1 = 0 := by simpa using hr
    exact ⟨-r, by rw [mul_neg, neg_eq_of_add_eq_zero_right hr]⟩
  have := hR.isDomain
  exact IsPrimitiveRoot.exists_iff_splits_X_pow_sub_one.2
    (splits_X_pow_sub_one_of_forall_natDegree_lt h)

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
