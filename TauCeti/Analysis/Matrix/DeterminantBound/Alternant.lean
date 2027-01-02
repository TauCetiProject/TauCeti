/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.Matrix.DeterminantBound
import TauCeti.Analysis.Matrix.DeterminantBound.Hadamard
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Data.Fin.Basic

/-!
# Norm bounds for alternant determinants

An alternant is a determinant `det [f_j (v_i)]`. This file bounds the norms of the two alternants in
the Harish-Chandra–Itzykson–Zuber formula, the Vandermonde determinant `det [v_i ^ j]` and the
exponential determinant `det [exp (a_i b_j)]`. These two bounds use the sup norm of the nodes.
The first is polynomial of degree `n (n - 1) / 2` and the second is exponential of
order one. Both follow from the factorial bound `Matrix.norm_det_le_factorial_prod`.

For nodes in a closed ball with arbitrary center, we also bound the product of pairwise
distances `∏_{i<j} ‖a j - a i‖` by applying Hadamard's inequality
(`Matrix.norm_det_le_sqrt_card_mul_pow`) to a Vandermonde matrix.

## Main results

* `Matrix.norm_det_vandermonde_le`: `‖det (vandermonde v)‖ ≤ n! * ‖v‖ ^ (n (n - 1) / 2)`.
* `Matrix.norm_det_exp_mul_le`: `‖det [exp (a i * b j)]‖ ≤ n! * exp ((∑ i, ‖a i‖) * ‖b‖)`.
* `Matrix.prod_prod_norm_sub_le_sqrt_pow` and `Matrix.prod_prod_norm_sub_le_pow_mul_sqrt_pow`
  bound this product by `√n ^ n` in the closed unit ball and by `R ^ N * √n ^ n` in a closed
  ball of radius `R`, where `N` counts the pairs `i < j`. Compare B. Braams,
  lean-DLMF, `DLMF/Selberg/EquilibriumAndTrace.lean`, `norm_toLp_vandermonde_row` and
  `prod_unitCircle_dist_le`, which bound the squared product on the unit circle.
-/

public section

open scoped Nat

namespace Matrix

/-- **Norm bound for the Vandermonde determinant.** The Vandermonde determinant of `n` nodes is at
most `n! * ‖v‖ ^ (n (n - 1) / 2)` in norm, where `‖v‖` is the largest norm of a node. -/
theorem norm_det_vandermonde_le {R : Type*} [SeminormedCommRing R] [NormOneClass R] {n : ℕ}
    (v : Fin n → R) : ‖(vandermonde v).det‖ ≤ n ! * ‖v‖ ^ n.choose 2 := by
  have h := norm_det_le_factorial_prod (vandermonde v)ᵀ (b := fun j ↦ ‖v‖ ^ (j : ℕ)) fun j i ↦ by
    rw [transpose_apply, vandermonde_apply]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
  rwa [det_transpose, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Fin.sum_val_eq_choose_two] at h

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

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Hadamard's bound for the ordinary Vandermonde determinant.** For `n` nodes in the closed
unit ball, the product of the pairwise distances `∏_{i < j} ‖a j - a i‖` is at most `√n ^ n`. -/
theorem prod_prod_norm_sub_le_sqrt_pow {n : ℕ} (a : Fin n → 𝕜) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖a j - a i‖ ≤ √n ^ n := by
  have h : ∀ i j, ‖vandermonde a i j‖ ≤ 1 := by
    intro i j
    rw [vandermonde_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ha i)
  simpa [det_vandermonde, norm_prod] using norm_det_le_sqrt_card_mul_pow h

open Finset in
/-- **Hadamard's bound for nodes in a closed ball.** For `n` nodes with `‖a i - c‖ ≤ R`, the
product of the pairwise distances `∏_{i < j} ‖a j - a i‖` is at most `R ^ N * √n ^ n`, where
`N = n.choose 2` is the number of pairs. -/
theorem prod_prod_norm_sub_le_pow_mul_sqrt_pow {n : ℕ} (a : Fin n → 𝕜) {c : 𝕜} {R : ℝ}
    (ha : ∀ i, ‖a i - c‖ ≤ R) :
    ∏ i, ∏ j ∈ Ioi i, ‖a j - a i‖ ≤ R ^ n.choose 2 * √n ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hR : 0 ≤ R := (norm_nonneg _).trans (ha ⟨0, hn⟩)
  have hex (i : Fin n) : ∃ u : 𝕜, ‖u‖ ≤ 1 ∧ R • u = a i - c := by
    have hi : a i - c ∈ Metric.closedBall (0 : 𝕜) R := mem_closedBall_zero_iff.mpr (ha i)
    rw [← smul_unitClosedBall_of_nonneg hR, Set.mem_smul_set] at hi
    simpa only [mem_closedBall_zero_iff] using hi
  choose u hu heq using hex
  have hau (i j : Fin n) : ‖a j - a i‖ = R * ‖u j - u i‖ := by
    rw [← norm_smul_of_nonneg hR, smul_sub, heq, heq, sub_sub_sub_cancel_right]
  simp_rw [hau, prod_mul_distrib]
  rw [← prod_prod_Iio_eq_prod_prod_Ioi (fun _ _ : Fin n ↦ R)]
  simp_rw [prod_const, Fin.card_Iio, prod_pow_eq_pow_sum, Fin.sum_val_eq_choose_two]
  gcongr
  exact prod_prod_norm_sub_le_sqrt_pow u hu

end Matrix
