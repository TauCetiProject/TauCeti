/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Rescale
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Geometric bounds on polynomial coefficients

If the coefficients of two polynomials have bounds `M ^ i` and `N ^ i`,
the coefficients of their product have bound `(M + N) ^ i`.
The normed ring of coefficients need not be commutative.
-/

public section

namespace Polynomial

variable {R : Type*} [NormedRing R]

/-- A bound on the coefficient of each order. -/
def GeometricCoeffBound (p : R[X]) (M : ℝ) : Prop := ∀ i : ℕ, ‖p.coeff i‖ ≤ M ^ i

section GeometricCoeffBound

variable {p q : R[X]} {M N : ℝ}

theorem geometricCoeffBound_iff : GeometricCoeffBound p M ↔ ∀ i : ℕ, ‖p.coeff i‖ ≤ M ^ i := Iff.rfl

theorem GeometricCoeffBound.norm_coeff_le (hp : GeometricCoeffBound p M) (i : ℕ) :
    ‖p.coeff i‖ ≤ M ^ i :=
  hp i

theorem geometricCoeffBound_one_zero (h1 : ‖(1 : R)‖ ≤ 1) : GeometricCoeffBound (1 : R[X]) 0 := by
  intro i
  cases i with
  | zero => simpa only [AddMonoidAlgebra.coeff_one_zero, pow_zero] using h1
  | succ i => simp [coeff_one]

theorem GeometricCoeffBound.nonneg (h : GeometricCoeffBound p M) : 0 ≤ M := by
  simpa only [pow_one] using (norm_nonneg _).trans (h 1)

theorem GeometricCoeffBound.mono (h : GeometricCoeffBound p M) (hle : M ≤ N) :
    GeometricCoeffBound p N :=
  fun i ↦ (h i).trans (pow_le_pow_left₀ h.nonneg hle i)

theorem GeometricCoeffBound.mul (hp : GeometricCoeffBound p M) (hq : GeometricCoeffBound q N) :
    GeometricCoeffBound (p * q) (M + N) := by
  intro i
  rw [coeff_mul, add_pow']
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun jk hjk ↦ ?_
  refine (norm_mul_le _ _).trans ((mul_le_mul (hp jk.1) (hq jk.2) (norm_nonneg _)
    (pow_nonneg hp.nonneg _)).trans ?_)
  rw [nsmul_eq_mul]
  have hj : jk.1 ≤ i := (Finset.mem_antidiagonal.mp hjk) ▸ Nat.le_add_right _ _
  exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp.nonneg _) (pow_nonneg hq.nonneg _))
    (by exact_mod_cast Nat.choose_pos hj)

theorem GeometricCoeffBound.rescale [NormedAlgebra ℝ R] (hp : GeometricCoeffBound p M) (t : ℝ) :
    GeometricCoeffBound (Polynomial.rescale t p) (‖t‖ * M) := by
  intro i
  rw [coeff_rescale, norm_smul, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (hp i) (by positivity)

end GeometricCoeffBound

end Polynomial
