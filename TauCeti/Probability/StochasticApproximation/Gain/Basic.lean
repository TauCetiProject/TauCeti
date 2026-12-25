/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Gain matrices of averaged stochastic approximation

Linearised stochastic approximation with steps `γ t` follows the error recursion
`y (t + 1) = (1 - γ t • A) *ᵥ y t - γ t • u t`, where the forcing `u t` collects the noise and the
linearisation residual. Averaging the iterates requires the sum `y 1 + ⋯ + y t`, which is a linear
combination of the initial error and the forcing terms:

`y 1 + ⋯ + y t = Bₜ *ᵥ y 0 - ∑ i < t, Bᵗᵢ *ᵥ u i`.

This file defines the coefficients `Bₜ` (`Matrix.initialGain`) and `Bᵗᵢ` (`Matrix.gainMatrix`)
through the ordered products of the step matrices `1 - γ t • A` (`Matrix.stepProduct`), and proves
this formula and the identity expressing `Bᵗᵢ - A⁻¹` through step products. Everything here is
algebra: the steps are arbitrary elements of a commutative ring.

## Main definitions

* `Matrix.stepProduct A γ i m`: the product `(1 - γ (i + m - 1) • A) * ⋯ * (1 - γ i • A)`.
* `Matrix.gainMatrix A γ t i`: the gain of the forcing `u i` in `y 1 + ⋯ + y t`, up to sign.
* `Matrix.initialGain A γ t`: the gain of the initial error `y 0` in `y 1 + ⋯ + y t`.

## Main results

* `Matrix.sum_succ_eq_initialGain_sub_sum_gainMatrix`: the formula for `y 1 + ⋯ + y t`.
* `Matrix.gainMatrix_sub_inv`: the gain error `Bᵗᵢ - A⁻¹` is an endpoint step product plus a sum
  of step products weighted by the differences `γ i - γ j`.
* `Matrix.gainMatrix_const`: for a constant step `η`, `Bᵗᵢ = A⁻¹ (1 - (1 - η A) ^ (t - i))`.
* `Matrix.gainMatrix_diagonal`: the gain matrices of a diagonal matrix are diagonal.
* `Matrix.gainMatrix_smul_one`: the gain matrices of a scalar matrix are scalar.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B.

The definitions and the algebraic identities are adapted from an earlier formalization by
V. Ilin, <https://github.com/TauCetiProject/TauCeti/pull/57695>.
-/

public section

open Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The product `(1 - γ (i + m - 1) • A) * ⋯ * (1 - γ i • A)` of the `m` step matrices starting at
time `i`, with later factors on the left. -/
def stepProduct (A : Matrix n n R) (γ : ℕ → R) (i : ℕ) : ℕ → Matrix n n R
  | 0 => 1
  | m + 1 => (1 - γ (i + m) • A) * stepProduct A γ i m

/-- The step product of length zero is the identity matrix. -/
@[simp]
theorem stepProduct_zero (A : Matrix n n R) (γ : ℕ → R) (i : ℕ) : A.stepProduct γ i 0 = 1 :=
  (rfl)

/-- Lengthening a step product multiplies it on the left by the latest step matrix. -/
theorem stepProduct_succ (A : Matrix n n R) (γ : ℕ → R) (i m : ℕ) :
    A.stepProduct γ i (m + 1) = (1 - γ (i + m) • A) * A.stepProduct γ i m :=
  (rfl)

/-- A step product splits after its first `m` factors, the later factors being on the left. -/
theorem stepProduct_add (A : Matrix n n R) (γ : ℕ → R) (i m k : ℕ) :
    A.stepProduct γ i (m + k) = A.stepProduct γ (i + m) k * A.stepProduct γ i m := by
  induction k with
  | zero => simp
  | succ k ih => simp only [← Nat.add_assoc, stepProduct_succ, ih, mul_assoc]

/-- A step product with its earliest step matrix split off on the right. -/
theorem stepProduct_succ' (A : Matrix n n R) (γ : ℕ → R) (i m : ℕ) :
    A.stepProduct γ i (m + 1) = A.stepProduct γ (i + 1) m * (1 - γ i • A) := by
  rw [Nat.add_comm, stepProduct_add]
  simp [stepProduct_succ]

/-- For a constant schedule the step products are the powers of the step matrix. -/
@[simp]
theorem stepProduct_const (A : Matrix n n R) (η : R) (i m : ℕ) :
    A.stepProduct (fun _ ↦ η) i m = (1 - η • A) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [stepProduct_succ, ih, pow_succ']

/-- The *gain matrix* `Bᵗᵢ`: the matrix through which the forcing at time `i` enters, up to sign,
the sum of the first `t` updated errors. It is `0` when `t ≤ i`. -/
def gainMatrix (A : Matrix n n R) (γ : ℕ → R) (t i : ℕ) : Matrix n n R :=
  γ i • ∑ m ∈ range (t - i), A.stepProduct γ (i + 1) m

/-- The gain matrix is the step size times the sum of the subsequent step products. -/
theorem gainMatrix_def (A : Matrix n n R) (γ : ℕ → R) (t i : ℕ) :
    A.gainMatrix γ t i = γ i • ∑ m ∈ range (t - i), A.stepProduct γ (i + 1) m :=
  (rfl)

/-- Forcing at time `i` has no effect on the errors up to time `t ≤ i`. -/
@[simp]
theorem gainMatrix_eq_zero_of_le (A : Matrix n n R) (γ : ℕ → R) {t i : ℕ} (h : t ≤ i) :
    A.gainMatrix γ t i = 0 := by
  simp [gainMatrix_def, Nat.sub_eq_zero_of_le h]

/-- The *initial gain* `Bₜ`: the matrix through which the initial error enters the sum of the
first `t` updated errors. -/
def initialGain (A : Matrix n n R) (γ : ℕ → R) (t : ℕ) : Matrix n n R :=
  ∑ m ∈ range t, A.stepProduct γ 0 (m + 1)

/-- The initial gain is the sum of the nonempty step products starting at time zero. -/
theorem initialGain_def (A : Matrix n n R) (γ : ℕ → R) (t : ℕ) :
    A.initialGain γ t = ∑ m ∈ range t, A.stepProduct γ 0 (m + 1) :=
  (rfl)

/-- The initial gain at time zero vanishes. -/
@[simp]
theorem initialGain_zero (A : Matrix n n R) (γ : ℕ → R) : A.initialGain γ 0 = 0 := by
  simp [initialGain_def]

/-- The initial gain is, up to the step size `γ 0`, the gain matrix of time `0` times the first
step matrix. -/
theorem smul_initialGain (A : Matrix n n R) (γ : ℕ → R) (t : ℕ) :
    γ 0 • A.initialGain γ t = A.gainMatrix γ t 0 * (1 - γ 0 • A) := by
  simp only [initialGain_def, gainMatrix_def, stepProduct_succ', Nat.sub_zero, smul_mul_assoc,
    sum_mul]

/-- The gain error `Bᵗᵢ - A⁻¹` is minus `A⁻¹` times the step product up to time `t`, plus the sum
of the shorter step products weighted by the differences between the step size at time `i` and the
later ones. -/
theorem gainMatrix_sub_inv {A : Matrix n n R} (hA : IsUnit A) (γ : ℕ → R) (t i : ℕ) :
    A.gainMatrix γ t i - A⁻¹ = -(A⁻¹ * A.stepProduct γ (i + 1) (t - i)) +
      ∑ m ∈ range (t - i), (γ i - γ (i + 1 + m)) • A.stepProduct γ (i + 1) m := by
  have hinv : A⁻¹ * A = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA)
  -- `γ j • Φ` is `A⁻¹` times the decrement of the step products `Φ`, so its sum telescopes
  have hsum (M : ℕ) : ∑ m ∈ range M, γ (i + 1 + m) • A.stepProduct γ (i + 1) m =
      A⁻¹ - A⁻¹ * A.stepProduct γ (i + 1) M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih, stepProduct_succ]
      simp only [sub_mul, mul_sub, one_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hinv]
      abel
  simp only [gainMatrix_def, smul_sum, sub_smul, sum_sub_distrib, hsum]
  abel

/-- **The gains of a constant schedule.** For a constant step `η` and an invertible `A`, the gain
matrix is `Bᵗᵢ = A⁻¹ (1 - (1 - η A) ^ (t - i))`; in particular it is `0` when `t ≤ i`. -/
theorem gainMatrix_const {A : Matrix n n R} (hA : IsUnit A) (η : R) (t i : ℕ) :
    A.gainMatrix (fun _ ↦ η) t i = A⁻¹ * (1 - (1 - η • A) ^ (t - i)) := by
  have h := gainMatrix_sub_inv hA (fun _ ↦ η) t i
  simp only [sub_self, zero_smul, sum_const_zero, add_zero, stepProduct_const] at h
  rw [mul_sub, mul_one, ← neg_add_eq_sub, ← h]
  abel

/-- The step products of a diagonal matrix `diagonal d` are the diagonal matrices of the products
of the scalar steps `1 - γ k * d j`. -/
theorem stepProduct_diagonal (d : n → R) (γ : ℕ → R) (i m : ℕ) :
    (diagonal d).stepProduct γ i m = diagonal fun j ↦ ∏ k ∈ range m, (1 - γ (i + k) * d j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [stepProduct_succ, ih, ← diagonal_one, ← diagonal_smul, diagonal_sub, diagonal_mul_diagonal]
    simp only [prod_range_succ, Pi.smul_apply, smul_eq_mul]
    congr 1
    ext j
    ring

/-- The gain matrices of a diagonal matrix `diagonal d` are diagonal matrices. -/
theorem gainMatrix_diagonal (d : n → R) (γ : ℕ → R) (t i : ℕ) :
    (diagonal d).gainMatrix γ t i =
      diagonal fun j ↦ γ i * ∑ m ∈ range (t - i), ∏ k ∈ range m, (1 - γ (i + 1 + k) * d j) := by
  ext j l
  rcases eq_or_ne j l with rfl | hjl
  · simp [gainMatrix_def, stepProduct_diagonal, mul_sum]
  · simp [gainMatrix_def, stepProduct_diagonal, hjl]

/-- The step products of a scalar matrix `a • 1` are the scalar matrices of the products of the
scalar steps `1 - γ k * a`. -/
theorem stepProduct_smul_one (a : R) (γ : ℕ → R) (i m : ℕ) :
    (a • 1 : Matrix n n R).stepProduct γ i m = (∏ k ∈ range m, (1 - γ (i + k) * a)) • 1 := by
  rw [smul_one_eq_diagonal, stepProduct_diagonal, smul_one_eq_diagonal]

/-- The gain matrices of a scalar matrix `a • 1` are scalar matrices. -/
theorem gainMatrix_smul_one (a : R) (γ : ℕ → R) (t i : ℕ) :
    (a • 1 : Matrix n n R).gainMatrix γ t i =
      (γ i * ∑ m ∈ range (t - i), ∏ k ∈ range m, (1 - γ (i + 1 + k) * a)) • 1 := by
  rw [smul_one_eq_diagonal, gainMatrix_diagonal, smul_one_eq_diagonal]

/-- The error at time `t` in terms of the initial error and the forcing. -/
private theorem eq_stepProduct_sub_sum {A : Matrix n n R} {γ : ℕ → R} {y u : ℕ → n → R}
    (hy : ∀ t, y (t + 1) = (1 - γ t • A) *ᵥ y t - γ t • u t) (t : ℕ) :
    y t = A.stepProduct γ 0 t *ᵥ y 0 -
      ∑ i ∈ range t, (γ i • A.stepProduct γ (i + 1) (t - (i + 1))) *ᵥ u i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hterm : ∀ i ∈ range t, (γ i • A.stepProduct γ (i + 1) (t + 1 - (i + 1))) *ᵥ u i =
        (1 - γ t • A) *ᵥ ((γ i • A.stepProduct γ (i + 1) (t - (i + 1))) *ᵥ u i) := by
      intro i hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.mp hi)
      have h1 : i + k + 1 + 1 - (i + 1) = k + 1 := by omega
      have h2 : i + k + 1 - (i + 1) = k := by omega
      have h3 : i + 1 + k = i + k + 1 := by omega
      rw [h1, h2, stepProduct_succ, h3, mulVec_mulVec, mul_smul_comm]
    rw [sum_range_succ, sum_congr rfl hterm, ← mulVec_sum, hy t, ih]
    simp [stepProduct_succ, mulVec_sub, mulVec_mulVec, smul_mulVec, sub_sub]

/-- **The averaged error through the gains.** If `y (t + 1) = (1 - γ t • A) *ᵥ y t - γ t • u t`,
then the sum of the first `t` updated errors is the initial gain applied to `y 0` minus the sum of
the gain matrices applied to the forcing. -/
theorem sum_succ_eq_initialGain_sub_sum_gainMatrix {A : Matrix n n R} {γ : ℕ → R}
    {y u : ℕ → n → R} (hy : ∀ t, y (t + 1) = (1 - γ t • A) *ᵥ y t - γ t • u t) (t : ℕ) :
    ∑ j ∈ range t, y (j + 1) =
      A.initialGain γ t *ᵥ y 0 - ∑ i ∈ range t, A.gainMatrix γ t i *ᵥ u i := by
  simp_rw [eq_stepProduct_sub_sum hy (_ + 1), Nat.add_sub_add_right, sum_sub_distrib,
    initialGain_def, sum_mulVec, gainMatrix_def, smul_sum, sum_mulVec]
  rw [sum_range_diag_flip t (fun i m ↦ (γ i • A.stepProduct γ (i + 1) m) *ᵥ u i)]

end Matrix
