/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Group.ForwardDiff.Basic

/-!
# The inverse of the matrix of binomial coefficients

The upper triangular matrix `[(j choose i)]`, `0 ≤ i, j < n`, has inverse
`[(-1) ^ (j - i) (j choose i)]`. This is binomial inversion read as a statement about matrices:
multiplying a row vector `(a 0, …, a (n - 1))` by the first matrix gives the binomial sums
`b j = ∑ i ≤ j, (j choose i) a i`, and multiplying by the second one recovers `a` from `b`. The
version for sequences is `TauCeti.sum_choose_eq_iff`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press,
  2012, §2.1, equations (2.9)–(2.10).
-/

public section

open Finset Matrix

namespace TauCeti.Matrix

/-- The matrix `[(j choose i)]` times the matrix `[(-1) ^ (j - i) (j choose i)]` is the
identity. -/
theorem of_choose_mul_of_neg_one_pow_sub_mul_choose (R : Type*) [Ring R] (n : ℕ) :
    (of fun i j : Fin n ↦ ((j : ℕ).choose i : R)) *
      (of fun i j : Fin n ↦ (-1 : R) ^ (j - i : ℕ) * (j : ℕ).choose i) = 1 := by
  ext i j
  calc
    _ = ∑ k ∈ range n, (-1 : R) ^ (j - k : ℕ) * (j : ℕ).choose k * k.choose i := by
      simp only [Matrix.mul_apply, of_apply, (Nat.cast_commute _ _).eq]
      exact Fin.sum_univ_eq_sum_range
        (fun k ↦ (-1 : R) ^ (j - k : ℕ) * (j : ℕ).choose k * k.choose i) n
    _ = ∑ k ∈ range (j + 1), (-1 : R) ^ (j - k : ℕ) * (j : ℕ).choose k * k.choose i :=
      eventually_constant_sum (fun k hk ↦ by simp [Nat.choose_eq_zero_of_lt hk]) j.isLt
    _ = (1 : Matrix (Fin n) (Fin n) R) i j := by
      simp [sum_range_neg_one_pow_sub_mul_choose_mul_choose, Matrix.one_apply, Fin.ext_iff,
        eq_comm (a := (i : ℕ))]

/-- The inverse of the matrix `[(j choose i)]` is `[(-1) ^ (j - i) (j choose i)]`. -/
theorem inv_of_choose (R : Type*) [CommRing R] (n : ℕ) :
    (of fun i j : Fin n ↦ ((j : ℕ).choose i : R))⁻¹ =
      of fun i j : Fin n ↦ (-1 : R) ^ (j - i : ℕ) * (j : ℕ).choose i :=
  inv_eq_right_inv (of_choose_mul_of_neg_one_pow_sub_mul_choose R n)

end TauCeti.Matrix
