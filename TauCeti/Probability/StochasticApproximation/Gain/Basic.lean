/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Gain matrices for averaged stochastic approximation

For the error recursion `y (t + 1) = (1 - γ t • A) *ᵥ y t - γ t • u t`, the sum of
`y 1, …, y t` is a linear combination of the initial error and the forcing terms. The
coefficients are `Matrix.initialGain` and the negatives of `Matrix.gainMatrix`, respectively.
The forcing can include both noise and a nonlinear linearization residual.

The gain error `Bᵗᵢ - A⁻¹` separates into an endpoint step product and a sum weighted by
step-size differences. This identity applies to arbitrary schedules and the difference sum
vanishes for constant steps.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B.
-/

public section

open Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The ordered product of `m` step matrices starting at time `i`, with later factors on the
left. -/
def stepProduct (A : Matrix n n R) (γ : ℕ → R) (i : ℕ) : ℕ → Matrix n n R
  | 0 => 1
  | m + 1 => (1 - γ (i + m) • A) * stepProduct A γ i m

/-- A step product of length zero is the identity matrix. -/
@[simp]
theorem stepProduct_zero (A : Matrix n n R) (γ : ℕ → R) (i : ℕ) :
    A.stepProduct γ i 0 = 1 := (rfl)

/-- Adding a step to a step product multiplies it on the left by the latest step matrix. -/
theorem stepProduct_succ (A : Matrix n n R) (γ : ℕ → R) (i m : ℕ) :
    A.stepProduct γ i (m + 1) = (1 - γ (i + m) • A) * A.stepProduct γ i m := (rfl)

/-- Splitting a step product after the first `m` steps puts the tail product on the left. -/
theorem stepProduct_add (A : Matrix n n R) (γ : ℕ → R) (i m k : ℕ) :
    A.stepProduct γ i (m + k) =
      A.stepProduct γ (i + m) k * A.stepProduct γ i m := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Nat.add_succ, stepProduct_succ, ih, Nat.add_assoc, mul_assoc]

/-- With a constant schedule, the step product is a power of the fixed step matrix. -/
@[simp]
theorem stepProduct_const (A : Matrix n n R) (η : R) (i m : ℕ) :
    A.stepProduct (fun _ ↦ η) i m = (1 - η • A) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [stepProduct_succ, ih, pow_succ']

/-- The gain of the forcing at time `i` in the sum of the first `t` updated iterates. It
includes the step size at time `i` and vanishes when `t ≤ i`. -/
def gainMatrix (A : Matrix n n R) (γ : ℕ → R) (t i : ℕ) : Matrix n n R :=
  γ i • ∑ m ∈ range (t - i), A.stepProduct γ (i + 1) m

/-- A gain is the step size times the sum of the subsequent step products. -/
theorem gainMatrix_def (A : Matrix n n R) (γ : ℕ → R) (t i : ℕ) :
    A.gainMatrix γ t i = γ i • ∑ m ∈ range (t - i), A.stepProduct γ (i + 1) m := (rfl)

/-- Future forcing has zero gain. -/
@[simp]
theorem gainMatrix_eq_zero_of_le (A : Matrix n n R) (γ : ℕ → R) {t i : ℕ} (h : t ≤ i) :
    A.gainMatrix γ t i = 0 := by
  simp [gainMatrix_def, Nat.sub_eq_zero_of_le h]

/-- The gain of the initial error in the sum of the first `t` updated iterates. -/
def initialGain (A : Matrix n n R) (γ : ℕ → R) (t : ℕ) : Matrix n n R :=
  ∑ m ∈ range t, A.stepProduct γ 0 (m + 1)

/-- The initial gain sums the nonempty step products starting at time zero. -/
theorem initialGain_def (A : Matrix n n R) (γ : ℕ → R) (t : ℕ) :
    A.initialGain γ t = ∑ m ∈ range t, A.stepProduct γ 0 (m + 1) := (rfl)

/-- The initial gain at time zero is zero. -/
@[simp]
theorem initialGain_zero (A : Matrix n n R) (γ : ℕ → R) : A.initialGain γ 0 = 0 := by
  simp [initialGain_def]

/-- The gain error equals the negative endpoint contribution plus the accumulated differences
between the forcing step size and the subsequent step sizes. -/
theorem gainMatrix_sub_inv (A : Matrix n n R) (hA : IsUnit A) (γ : ℕ → R) (t i : ℕ) :
    A.gainMatrix γ t i - A⁻¹ = -(A⁻¹ * A.stepProduct γ (i + 1) (t - i)) +
      ∑ m ∈ range (t - i), (γ i - γ (i + 1 + m)) • A.stepProduct γ (i + 1) m := by
  have hstep (m : ℕ) : γ (i + 1 + m) • A.stepProduct γ (i + 1) m =
      A⁻¹ * (A.stepProduct γ (i + 1) m - A.stepProduct γ (i + 1) (m + 1)) := by
    rw [stepProduct_succ, sub_mul, one_mul, sub_sub_cancel, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hA), one_mul]
  have hsum : (∑ m ∈ range (t - i), γ (i + 1 + m) • A.stepProduct γ (i + 1) m) =
      A⁻¹ - A⁻¹ * A.stepProduct γ (i + 1) (t - i) := by
    simp_rw [hstep, ← mul_sum, sum_range_sub', stepProduct_zero, mul_sub, mul_one]
  rw [gainMatrix_def, smul_sum]
  simp_rw [sub_smul, sum_sub_distrib, hsum]
  abel

/-- For a constant schedule, the gain error is entirely the endpoint contribution. -/
theorem gainMatrix_const_sub_inv (A : Matrix n n R) (hA : IsUnit A) (η : R) (t i : ℕ) :
    A.gainMatrix (fun _ ↦ η) t i - A⁻¹ = -(A⁻¹ * (1 - η • A) ^ (t - i)) := by
  rw [gainMatrix_sub_inv A hA]
  simp

private theorem iterate_eq_stepProduct_sub_sum (A : Matrix n n R) (γ : ℕ → R)
    (y u : ℕ → n → R)
    (hy : ∀ t, y (t + 1) = (1 - γ t • A) *ᵥ y t - γ t • u t) (t : ℕ) :
    y t = A.stepProduct γ 0 t *ᵥ y 0 -
      ∑ i ∈ range t, (γ i • A.stepProduct γ (i + 1) (t - (i + 1))) *ᵥ u i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hy t, ih, mulVec_sub, mulVec_sum, Finset.sum_range_succ]
    simp only [stepProduct_succ A γ 0 t, zero_add, ← mulVec_mulVec,
      Nat.sub_self, stepProduct_zero, smul_mulVec, one_mulVec, sub_sub]
    congr 2
    refine sum_congr rfl fun i hi ↦ ?_
    have hit := mem_range.mp hi
    have hlen : t + 1 - (i + 1) = t - (i + 1) + 1 := by omega
    have hidx : i + 1 + (t - (i + 1)) = t := by omega
    simp [hlen, stepProduct_succ, hidx, mulVec_smul, mulVec_mulVec]

/-- The sum of the first `t` updated errors splits into the initial gain applied to the
start and the gain-weighted forcing. For stochastic approximation this applies pathwise
with forcing given by the noise plus the nonlinear residual. -/
theorem sum_succ_eq_initialGain_sub_sum_gainMatrix (A : Matrix n n R) (γ : ℕ → R)
    (y u : ℕ → n → R)
    (hy : ∀ t, y (t + 1) = (1 - γ t • A) *ᵥ y t - γ t • u t) (t : ℕ) :
    ∑ j ∈ range t, y (j + 1) = A.initialGain γ t *ᵥ y 0 -
      ∑ i ∈ range t, A.gainMatrix γ t i *ᵥ u i := by
  simp_rw [iterate_eq_stepProduct_sub_sum A γ y u hy (_ + 1), Nat.add_sub_add_right,
    sum_sub_distrib, initialGain_def, sum_mulVec]
  rw [sum_range_diag_flip t (fun i m ↦ (γ i • A.stepProduct γ (i + 1) m) *ᵥ u i)]
  congr 1
  exact sum_congr rfl fun i _ ↦ by rw [gainMatrix_def, smul_sum, sum_mulVec]

end Matrix
