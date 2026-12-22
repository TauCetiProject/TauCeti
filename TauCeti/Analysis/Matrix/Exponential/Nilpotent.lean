/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.Exponential.Truncated
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Truncated exponentials of nilpotent complex matrices

For a complex square matrix `N`, the truncated exponential series `Matrix.expSeries N ell z` is
`∑ m < ell, (z ^ m / m!) • N ^ m` (`Matrix.expSeries_eq_sum_div`). It is defined without any
hypothesis on `N`, so that it can be differentiated term by term. When `N ^ ell = 0` it is the
matrix exponential `exp (z • N)` (`Matrix.expSeries_eq_exp`) and satisfies the one-parameter
group law (`Matrix.expSeries_mul`).

## Main results

* `Matrix.expSeries_eq_exp`: under `N ^ ell = 0`, the truncation is `exp (z • N)`.
* `Matrix.expSeries_mul`: under `N ^ ell = 0`, `expSeries N ell z * expSeries N ell w =
  expSeries N ell (z + w)`.
* `Matrix.expSeries_zero_left`: with a positive bound, the truncation of `0` is `1`.
* `Matrix.commute_sum_smul_pow`: two finite scalar polynomials in the same matrix commute.
-/

public section

noncomputable section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over `ℂ`, the truncated exponential series is `∑ m < ell, (z ^ m / m!) • N ^ m`. -/
theorem expSeries_eq_sum_div (N : Matrix ι ι ℂ) (ell : ℕ) (z : ℂ) :
    expSeries N ell z = ∑ m ∈ Finset.range ell, (z ^ m / m.factorial) • N ^ m := by
  simp [expSeries_def, div_eq_mul_inv]

/-- If `N ^ ell = 0`, the truncated exponential series of `N` is the matrix exponential. -/
theorem expSeries_eq_exp (N : Matrix ι ι ℂ) (ell : ℕ) (z : ℂ) (hN : N ^ ell = 0) :
    expSeries N ell z = NormedSpace.exp (z • N) := by
  rw [NormedSpace.exp_eq_sum_of_pow_eq_zero ℂ (by rw [smul_pow, hN, smul_zero]),
    expSeries_eq_sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_pow, smul_smul, div_eq_inv_mul]

/-- If `N ^ ell = 0`, the truncated exponential series form a one-parameter group. -/
theorem expSeries_mul (N : Matrix ι ι ℂ) (ell : ℕ) (z w : ℂ) (hN : N ^ ell = 0) :
    expSeries N ell z * expSeries N ell w = expSeries N ell (z + w) := by
  rw [expSeries_eq_exp N ell z hN, expSeries_eq_exp N ell w hN,
    expSeries_eq_exp N ell (z + w) hN, add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl N).smul_left z).smul_right w)]

/-- With a positive truncation bound, the truncated exponential series of the zero matrix is the
identity. -/
@[simp]
theorem expSeries_zero_left {ell : ℕ} (hell : 0 < ell) (z : ℂ) :
    expSeries (0 : Matrix ι ι ℂ) ell z = 1 := by
  rw [expSeries_eq_exp 0 ell z (zero_pow hell.ne'), smul_zero, NormedSpace.exp_zero]

/-- Any two finite scalar polynomials in the same matrix commute. -/
theorem commute_sum_smul_pow (N : Matrix ι ι ℂ) (s t : Finset ℕ) (a b : ℕ → ℂ) :
    Commute (∑ m ∈ s, a m • N ^ m) (∑ n ∈ t, b n • N ^ n) :=
  Commute.sum_left _ _ _ fun m _ ↦ Commute.sum_right _ _ _ fun n _ ↦
    ((Commute.pow_pow_self N m n).smul_left (a m)).smul_right (b n)

end Matrix
