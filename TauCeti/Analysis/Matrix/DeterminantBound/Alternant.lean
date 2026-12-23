/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Matrix.DeterminantBound
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Norm bounds for alternant determinants

An alternant is a determinant `det [f_j (v_i)]`. This file bounds the norms of the two alternants in
the Harish-Chandra–Itzykson–Zuber formula, the Vandermonde determinant `det [v_i ^ j]` and the
exponential determinant `det [exp (a_i b_j)]`. Both bounds are explicit and use the sup norm of the
vector of nodes: the first is polynomial of degree `n (n - 1) / 2` and the second is exponential of
order one. They follow from the factorial bound `Matrix.norm_det_le_factorial_prod`.

## Main results

* `Matrix.norm_det_vandermonde_le`: `‖det (vandermonde v)‖ ≤ n! * ‖v‖ ^ (n (n - 1) / 2)`.
* `Matrix.norm_det_exp_mul_le`: `‖det [exp (a i * b j)]‖ ≤ n! * exp ((∑ i, ‖a i‖) * ‖b‖)`.
-/

public section

open scoped Nat

namespace Matrix

/-- **Norm bound for the Vandermonde determinant.** The Vandermonde determinant of `n` nodes is at
most `n! * ‖v‖ ^ (n (n - 1) / 2)` in norm, where `‖v‖` is the largest norm of a node. -/
theorem norm_det_vandermonde_le {R : Type*} [SeminormedCommRing R] [NormOneClass R] {n : ℕ}
    (v : Fin n → R) : ‖(vandermonde v).det‖ ≤ n ! * ‖v‖ ^ n.choose 2 := by
  have hsum : ∑ j : Fin n, (j : ℕ) = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range fun j ↦ j, Finset.sum_range_id, Nat.choose_two_right]
  have h := norm_det_le_factorial_prod (vandermonde v)ᵀ (b := fun j ↦ ‖v‖ ^ (j : ℕ)) fun j i ↦ by
    rw [transpose_apply, vandermonde_apply]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
  rwa [det_transpose, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hsum] at h

/-- **Norm bound for the exponential alternant.** The determinant of the matrix with entries
`exp (a i * b j)` is at most `n! * exp ((∑ i, ‖a i‖) * ‖b‖)` in norm, where `n` is the size of the
matrix and `‖b‖` is the largest norm of an entry of `b`. -/
theorem norm_det_exp_mul_le {ι 𝔸 : Type*} [Fintype ι] [DecidableEq ι] [NormedCommRing 𝔸]
    [NormOneClass 𝔸] [NormedAlgebra ℚ 𝔸] (a b : ι → 𝔸) :
    ‖(of fun i j ↦ NormedSpace.exp (a i * b j)).det‖ ≤
      (Fintype.card ι)! * Real.exp ((∑ i, ‖a i‖) * ‖b‖) := by
  rw [Finset.sum_mul, Real.exp_sum]
  refine norm_det_le_factorial_prod _ fun i j ↦ ?_
  rw [of_apply]
  refine (TauCeti.norm_exp_le_exp_norm norm_one.le _).trans (Real.exp_le_exp.2 ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm b j) (norm_nonneg _))

end Matrix
