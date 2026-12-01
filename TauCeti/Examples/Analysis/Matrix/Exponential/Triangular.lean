/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Triangular.Log
public import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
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

/-- The exponential of a complex number is `Complex.exp`. -/
private theorem exp_complex (z : ℂ) : exp z = Complex.exp z := by
  rw [Complex.exp_eq_exp_ℂ]

/-- `n = 1`: the exponential of a real scalar `(t)` is `(e^t)`. -/
theorem exp_one_by_one (t : ℝ) :
    exp (!![(t : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) = !![(Real.exp t : ℂ)] := by
  have h : (!![(t : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) = diagonal ![(t : ℂ)] := by
    ext i j
    fin_cases i; fin_cases j
    rfl
  rw [h, exp_diagonal]
  ext i j
  fin_cases i; fin_cases j
  simp [exp_complex, Complex.ofReal_exp]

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
  have h (z : ℂ) : (!![z] : Matrix (Fin 1) (Fin 1) ℂ) = diagonal ![z] := by
    ext i j
    fin_cases i; fin_cases j
    rfl
  rw [h, h, exp_diagonal, exp_diagonal]
  congr 1
  ext i
  fin_cases i
  simp [exp_complex, Complex.exp_two_pi_mul_I]

/-- **`n = 2`, distinct diagonal entries**: for real `a ≠ b` and complex `x`,
`exp [[a, x], [0, b]] = [[eᵃ, x (eᵃ - eᵇ) / (a - b)], [0, eᵇ]]`. -/
theorem exp_two_of_ne {a b : ℝ} (hab : a ≠ b) (x : ℂ) :
    exp (!![(a : ℂ), x; 0, (b : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.exp a : ℂ), x * ((Real.exp a - Real.exp b) / (a - b) : ℝ); 0, (Real.exp b : ℂ)] := by
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  set c : ℂ := x / ((b : ℂ) - a)
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, c; 0, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![1, -c; 0, 1]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 (Matrix.isUnit_det_of_right_inverse hPQ)
  -- diagonalize: `[[a, x], [0, b]] = P diag(a, b) P⁻¹`
  have hX : (!![(a : ℂ), x; 0, (b : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
      P * diagonal ![(a : ℂ), (b : ℂ)] * P⁻¹ := by
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, c, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
    field_simp
    ring
  rw [hX, exp_conj P _ hP, exp_diagonal, hinv]
  have hab' : (a : ℂ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Q, c, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal, exp_complex,
      Complex.ofReal_exp]
  field_simp
  ring

/-- **`n = 2`, equal diagonal entries**: the removable value, `exp [[a, x], [0, a]] =
[[eᵃ, x eᵃ], [0, eᵃ]]`. -/
theorem exp_two_self (a : ℝ) (x : ℂ) :
    exp (!![(a : ℂ), x; 0, (a : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.exp a : ℂ), x * Real.exp a; 0, (Real.exp a : ℂ)] := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![0, x; 0, 0]
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun _ ↦ (a : ℂ)
  have hX : (!![(a : ℂ), x; 0, (a : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) = D + N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, N]
  have hcomm : Commute D N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, N, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hN : N ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hX, exp_add_of_commute _ _ hcomm, exp_diagonal, exp_eq_one_add_of_sq_eq_zero ℂ hN]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N, Matrix.mul_apply, Fin.sum_univ_two, exp_complex, Complex.ofReal_exp, mul_comm]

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
  simp at hpos
  norm_num at hpos

end TauCeti.TriangularExponential
