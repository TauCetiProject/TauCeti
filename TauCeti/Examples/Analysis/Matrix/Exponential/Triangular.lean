/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Triangular.Log
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The exponential of upper-triangular matrices with real diagonal: checks

Checks for the exponential bijection `Matrix.bijOn_exp_upperTriangular_realDiagonal` between the
upper-triangular complex matrices with real diagonal and those with positive real diagonal, and
its inverse `Matrix.triangularLog`.

* `n = 1`: the exponential of `(t)` is `(e^t)` and the logarithm of `(r)`, `r > 0`, is `(log r)`;
  on all of `ℂ` the exponential is not injective (`(2πi)` and `(0)` both go to `1`), which is why
  the diagonal is required real.
* `n = 2`: for real `a ≠ b` and complex `x`,
  `exp [[a, x], [0, b]] = [[eᵃ, x (eᵃ - eᵇ) / (a - b)], [0, eᵇ]]`
  (`TauCeti.TriangularExponential.exp_two_of_ne`), and at `a = b` the removable value is `x eᵃ`
  (`TauCeti.TriangularExponential.exp_two_self`). At `a = 1`, `b = 0`, `x = 1` this is
  `[[e, e - 1], [0, 1]]`, and the logarithm recovers `[[1, 1], [0, 0]]`.
* Positivity is load-bearing: `diag(-1, 1)` is upper triangular with real diagonal and invertible,
  but it is not the exponential of any upper-triangular matrix with real diagonal.
-/

public section

open Matrix NormedSpace

open scoped ComplexOrder

namespace TauCeti.TriangularExponential

section Computations

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- `n = 1`: the exponential of a real scalar `(t)` is `(e^t)`. -/
theorem exp_one_by_one (t : ℝ) :
    exp (!![(t : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) = !![(Real.exp t : ℂ)] := by
  rw [← diagonal_vec1, ← diagonal_vec1, exp_diagonal]
  congr 1
  ext i
  fin_cases i
  simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- `n = 1`: the logarithm of a positive real scalar `(r)` is `(log r)`. -/
theorem triangularLog_one_by_one (r : ℝ) :
    triangularLog 1 (!![(r : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) = !![(Real.log r : ℂ)] := by
  ext i j
  fin_cases i; fin_cases j
  simp

/-- `n = 1`: without the real-diagonal condition the exponential is not injective, since
`exp (2πi) = exp 0 = 1`. -/
theorem exp_one_by_one_two_pi_I :
    exp (!![2 * Real.pi * Complex.I] : Matrix (Fin 1) (Fin 1) ℂ) =
      exp (!![0] : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [← diagonal_vec1, ← diagonal_vec1, exp_diagonal, exp_diagonal]
  congr 1
  ext i
  fin_cases i
  simp [← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I]

/-- `n = 2`, any real diagonal: `exp [[a, x], [0, b]] = [[eᵃ, x · dslope exp a b], [0, eᵇ]]`,
read off entrywise from `Matrix.IsUpperTriangular.exp_apply_eq_dslope_mul_add`. -/
private theorem exp_two (a b : ℝ) (x : ℂ) :
    exp (!![(a : ℂ), x; 0, (b : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.exp a : ℂ), x * (dslope Real.exp a b : ℝ); 0, (Real.exp b : ℂ)] := by
  have hX : (!![(a : ℂ), x; 0, (b : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp] using hX.exp_apply_diag 0
  · have h := hX.exp_apply_eq_dslope_mul_add 0 1 (by decide) fun k _ ↦ by fin_cases k <;> simp
    rw [triangularExpRemainder_eq_zero_of_gap_one _ 0 1 _ rfl, add_zero, mul_comm] at h
    simpa using h
  · exact hX.exp (show (0 : Fin 2) < 1 by decide)
  · simpa [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp] using hX.exp_apply_diag 1

/-- **`n = 2`, distinct diagonal entries**: for real `a ≠ b` and complex `x`,
`exp [[a, x], [0, b]] = [[eᵃ, x (eᵃ - eᵇ) / (a - b)], [0, eᵇ]]`. -/
theorem exp_two_of_ne {a b : ℝ} (hab : a ≠ b) (x : ℂ) :
    exp (!![(a : ℂ), x; 0, (b : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.exp a : ℂ), x * ((Real.exp a - Real.exp b) / (a - b) : ℝ); 0, (Real.exp b : ℂ)] := by
  rw [exp_two, dslope_of_ne _ hab.symm, slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- **`n = 2`, equal diagonal entries**: the removable value, `exp [[a, x], [0, a]] =
[[eᵃ, x eᵃ], [0, eᵃ]]`. -/
theorem exp_two_self (a : ℝ) (x : ℂ) :
    exp (!![(a : ℂ), x; 0, (a : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.exp a : ℂ), x * Real.exp a; 0, (Real.exp a : ℂ)] := by
  rw [exp_two, dslope_same, Real.deriv_exp]

/-- `n = 2`, `a = 1`, `b = 0`, `x = 1`: `exp [[1, 1], [0, 0]] = [[e, e - 1], [0, 1]]`. -/
theorem exp_two_one_one_zero :
    exp (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.exp 1 : ℂ), (Real.exp 1 - 1 : ℝ); 0, 1] := by
  have h := exp_two_of_ne (a := 1) (b := 0) one_ne_zero 1
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Real.exp_zero, sub_zero, div_one,
    one_mul] at h
  rw [h]

/-- `n = 2`: the logarithm recovers `[[1, 1], [0, 0]]` from `[[e, e - 1], [0, 1]]`, in particular
the off-diagonal entry `x = (e - 1) / (e - 1) = 1`. -/
theorem triangularLog_two_exp_one_one_zero :
    triangularLog 2 (!![(Real.exp 1 : ℂ), (Real.exp 1 - 1 : ℝ); 0, 1] :
        Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 0] := by
  rw [← exp_two_one_one_zero]
  refine triangularLog_exp ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp

end Computations

/-- **Positivity is load-bearing**: `diag(-1, 1)` is not the exponential of an upper-triangular
matrix with real diagonal, since such exponentials have positive diagonal. -/
theorem exp_ne_diagonal_neg_one_one {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsUpperTriangular)
    (hreal : ∀ i, Complex.im (X i i) = 0) :
    exp X ≠ diagonal ![-1, 1] := by
  intro h
  have hpos : (0 : ℂ) < diagonal ![(-1 : ℂ), 1] 0 0 := by
    convert Matrix.IsUpperTriangular.exp_apply_diag_pos hX 0 (hreal 0) using 1
    exact congrFun (congrFun h.symm 0) 0
  norm_num at hpos

end TauCeti.TriangularExponential
