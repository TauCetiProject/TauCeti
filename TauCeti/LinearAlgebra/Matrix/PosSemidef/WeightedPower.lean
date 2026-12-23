/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Module

/-!
# Powers of a matrix that is positive in a weighted inner product

Let `A` be a positive semidefinite matrix. A square matrix `S` is self-adjoint and positive for
the semi-inner product `⟪x, y⟫ = x* A y` exactly when `A * S` is positive semidefinite. This file
proves, in terms of `A * S` alone, two facts which for `A = 1` are read off from the eigenvalues
of `S`:

* `A * S ^ n` is positive semidefinite for every `n`;
* `A * S ^ n * (1 + n • (1 - S)) ≤ A` in the Loewner order. This is the matrix form of the
  inequality `s ^ n * (1 + n * (1 - s)) ≤ 1` for `0 ≤ s`.

The matrices `S = 1 - W⁻¹ * A` with `A ≤ W` satisfy the hypothesis. They are the iteration matrices
of the symmetric linear iterations `x ↦ x + W⁻¹ * (b - A * x)`.

The proofs are algebraic, so the scalars can be any star-ordered ring, commutative where an inverse
occurs.

## Main results

* `Matrix.IsHermitian.exists_mul_pow_eq_conjTranspose_mul_mul`: if `A * S = Bᴴ * A * B`, then
  `A * S ^ n` has this form too.
* `Matrix.PosSemidef.mul_pow_of_mul`: `A * S ^ n` is positive semidefinite.
* `Matrix.PosSemidef.sub_mul_pow_mul_one_add_nsmul`: `A * S ^ n * (1 + n • (1 - S)) ≤ A`.
* `Matrix.PosSemidef.mul_one_sub_inv_mul`: `A * (1 - W⁻¹ * A)` is positive semidefinite for
  `0 ≤ A ≤ W`.
-/

public section

namespace Matrix.PosSemidef

section Ring

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [PartialOrder R] [StarRing R]
  {A S : Matrix n n R}

omit [PartialOrder R] in
/-- If `A` is Hermitian and `A * S = Bᴴ * A * B` for some `B`, then every `A * S ^ k` has this form
too. -/
theorem _root_.Matrix.IsHermitian.exists_mul_pow_eq_conjTranspose_mul_mul (hA : A.IsHermitian)
    {B : Matrix n n R} (hS : A * S = Bᴴ * A * B) (k : ℕ) :
    ∃ C : Matrix n n R, A * S ^ k = Cᴴ * A * C := by
  have hAS : Sᴴ * A = A * S := by
    simpa only [conjTranspose_mul, hA.eq, ← hS] using
      (isHermitian_conjTranspose_mul_mul B hA).eq
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp⟩
  | one => exact ⟨B, by simpa using hS⟩
  | more k ih _ =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C * S, ?_⟩
    calc A * S ^ (k + 2) = Sᴴ * (A * S ^ k) * S := by
          rw [← Matrix.mul_assoc, hAS, pow_succ, pow_succ']
          simp only [Matrix.mul_assoc]
      _ = (C * S)ᴴ * A * (C * S) := by
          rw [hC, conjTranspose_mul]
          simp only [Matrix.mul_assoc]

/-- If `A` and `A * S` are positive semidefinite, then so is `A * S ^ k` for every `k`. -/
theorem mul_pow_of_mul (hA : A.PosSemidef) (hS : (A * S).PosSemidef) (k : ℕ) :
    (A * S ^ k).PosSemidef := by
  -- `S` is self-adjoint for the form `A`.
  have hAS : Sᴴ * A = A * S := by
    simpa only [conjTranspose_mul, hA.isHermitian.eq] using hS.isHermitian.eq
  induction k using Nat.twoStepInduction with
  | zero => simpa using hA
  | one => simpa using hS
  | more k ih _ =>
    have h : A * S ^ (k + 2) = Sᴴ * (A * S ^ k) * S := by
      rw [← Matrix.mul_assoc, hAS, pow_succ, pow_succ']
      simp only [Matrix.mul_assoc]
    rw [h]
    exact ih.conjTranspose_mul_mul_same S

/-- If `A` and `A * S` are positive semidefinite, then `A * S ^ k * (1 + k • (1 - S)) ≤ A` in the
Loewner order, for every `k`. -/
theorem sub_mul_pow_mul_one_add_nsmul [AddLeftMono R] (hA : A.PosSemidef)
    (hS : (A * S).PosSemidef) (k : ℕ) :
    (A - A * S ^ k * (1 + k • (1 - S))).PosSemidef := by
  induction k with
  | zero => simpa using PosSemidef.zero
  | succ k ih =>
    -- The left side decreases from `k` to `k + 1` by `(k + 1) (1 - S)* A S ^ k (1 - S)`.
    have hAS : (1 - S)ᴴ * A = A * (1 - S) := by
      have h : Sᴴ * A = A * S := by
        simpa only [conjTranspose_mul, hA.isHermitian.eq] using hS.isHermitian.eq
      rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, h, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one]
    have hstep : (1 - S)ᴴ * (A * S ^ k) * (1 - S) = A * (S ^ k * ((1 - S) * (1 - S))) := by
      rw [← Matrix.mul_assoc, hAS, Matrix.mul_assoc A,
        ((Commute.one_left (S ^ k)).sub_left (Commute.self_pow S k)).eq]
      simp only [Matrix.mul_assoc]
    have h : A - A * S ^ (k + 1) * (1 + (k + 1) • (1 - S)) =
        A - A * S ^ k * (1 + k • (1 - S)) +
          (k + 1) • ((1 - S)ᴴ * (A * S ^ k) * (1 - S)) := by
      rw [hstep, pow_succ]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
      module
    rw [h, ← Finset.card_range (k + 1), ← Finset.sum_const]
    exact ih.add (posSemidef_sum _ fun _ _ ↦
      (hA.mul_pow_of_mul hS k).conjTranspose_mul_mul_same (1 - S))

end Ring

/-- If `0 ≤ A ≤ W` in the Loewner order, then `A * (1 - W⁻¹ * A)` is positive semidefinite. Here
`W⁻¹` is Mathlib's total inverse, which is `0` for singular `W`. -/
theorem mul_one_sub_inv_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {A W : Matrix n n R} (hA : A.PosSemidef)
    (hWA : (W - A).PosSemidef) : (A * (1 - W⁻¹ * A)).PosSemidef := by
  by_cases hW : IsUnit W.det
  · have hWH : W⁻¹ᴴ = W⁻¹ := by
      simpa using (hWA.isHermitian.add hA.isHermitian).inv.eq
    -- `A S = S* A S + Q* (W - A) Q` with `Q = W⁻¹ A` and `S = 1 - Q`.
    have h : A * (1 - W⁻¹ * A) =
        (1 - W⁻¹ * A)ᴴ * A * (1 - W⁻¹ * A) + (W⁻¹ * A)ᴴ * (W - A) * (W⁻¹ * A) := by
      simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hWH, hA.isHermitian.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
        mul_nonsing_inv_cancel_left _ _ hW]
      abel
    rw [h]
    exact (hA.conjTranspose_mul_mul_same _).add (hWA.conjTranspose_mul_mul_same _)
  · simpa [nonsing_inv_apply_not_isUnit _ hW] using hA

end Matrix.PosSemidef
