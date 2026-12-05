/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Eigenvalues and the Neumann series of a row-stochastic matrix

The rows of a real row-stochastic matrix `P` are probability vectors, so `P` has norm at most `1`
for the `L∞` operator norm, the largest absolute row sum
(`Matrix.linfty_opNorm_le_one_of_mem_rowStochastic`). Acting on real or complex vectors, `P` does
not increase the sup norm (`Matrix.norm_map_mulVec_le_of_mem_rowStochastic`), so each of its real
or complex eigenvalues has norm at most `1`
(`Matrix.norm_le_one_of_map_mulVec_eq_smul_of_mem_rowStochastic`). The constant vectors are fixed
by `P`, so a nonzero constant eigenvector has eigenvalue `1`
(`Matrix.eq_one_of_map_mulVec_eq_smul_of_apply_eq`).

For a discount `0 ≤ c < 1`, and more generally for `|c| < 1`, the matrix `c • P` has norm
below `1`, and its Neumann series
converges to the inverse of `1 - c • P`: `∑ₖ (c • P) ^ k = Ring.inverse (1 - c • P)`
(`Matrix.hasSum_pow_smul_of_mem_rowStochastic`), in the entrywise topology of matrices, which
the operator norm induces.

## References

* M. L. Puterman, *Markov decision processes: discrete stochastic dynamic programming*, Wiley,
  1994, Appendix C.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Lemma 12.1.
-/

public section

open scoped NNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
/-- A real row-stochastic matrix has `L∞` operator norm at most `1`: each of its absolute row sums
is `1`. -/
theorem linfty_opNorm_le_one_of_mem_rowStochastic {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) : ‖P‖ ≤ 1 := by
  rw [linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.1 ?_
  push_cast
  simp only [Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_rowStochastic hP),
    sum_row_of_mem_rowStochastic hP, le_refl]

/-- A real row-stochastic matrix, acting on vectors over `ℝ` or `ℂ`, does not increase the sup
norm: every coordinate of `P *ᵥ v` is an average of coordinates of `v`. -/
theorem norm_map_mulVec_le_of_mem_rowStochastic {𝕜 : Type*} [RCLike 𝕜] {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) (v : n → 𝕜) : ‖P.map (algebraMap ℝ 𝕜) *ᵥ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ ?_
  calc ‖(P.map (algebraMap ℝ 𝕜) *ᵥ v) i‖ ≤ ∑ j, P i j * ‖v j‖ := by
        simp only [mulVec, dotProduct, map_apply]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [norm_mul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]
    _ ≤ ∑ j, P i j * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (nonneg_of_mem_rowStochastic hP)
    _ = ‖v‖ := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]

/-- An eigenvalue of a real row-stochastic matrix over `ℝ` or `ℂ` has norm at most `1`: if
`P *ᵥ v = c • v` for a nonzero vector `v`, then `‖c‖ ≤ 1`. -/
theorem norm_le_one_of_map_mulVec_eq_smul_of_mem_rowStochastic {𝕜 : Type*} [RCLike 𝕜]
    {P : Matrix n n ℝ} (hP : P ∈ rowStochastic ℝ n) {v : n → 𝕜} (hv : v ≠ 0) {c : 𝕜}
    (hc : P.map (algebraMap ℝ 𝕜) *ᵥ v = c • v) : ‖c‖ ≤ 1 := by
  have h : ‖c‖ * ‖v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul, ← norm_smul, ← hc]
    exact norm_map_mulVec_le_of_mem_rowStochastic hP v
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 hv)

/-- A real eigenvalue of a real row-stochastic matrix has absolute value at most `1`: if
`P *ᵥ v = c • v` for a nonzero vector `v`, then `|c| ≤ 1`. -/
theorem abs_le_one_of_mulVec_eq_smul_of_mem_rowStochastic {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) {v : n → ℝ} (hv : v ≠ 0) {c : ℝ} (hc : P *ᵥ v = c • v) :
    |c| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact norm_le_one_of_map_mulVec_eq_smul_of_mem_rowStochastic hP hv (by simpa using hc)

/-- A real row-stochastic matrix fixes the constant vectors over `ℝ` or `ℂ`. -/
theorem map_mulVec_const_of_mem_rowStochastic {𝕜 : Type*} [RCLike 𝕜] {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) (a : 𝕜) :
    P.map (algebraMap ℝ 𝕜) *ᵥ (fun _ ↦ a) = fun _ ↦ a := by
  funext i
  simp only [mulVec, dotProduct, map_apply, ← Finset.sum_mul, ← map_sum,
    sum_row_of_mem_rowStochastic hP, map_one, one_mul]

/-- A nonzero constant eigenvector of a real row-stochastic matrix over `ℝ` or `ℂ` has
eigenvalue `1`. -/
theorem eq_one_of_map_mulVec_eq_smul_of_apply_eq {𝕜 : Type*} [RCLike 𝕜] {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) {v : n → 𝕜} (hv : v ≠ 0) {c : 𝕜}
    (hc : P.map (algebraMap ℝ 𝕜) *ᵥ v = c • v) (hconst : ∀ i j, v i = v j) : c = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hv' : v = fun _ ↦ v i := funext fun j ↦ hconst j i
  have h := congrFun hc i
  rw [hv', map_mulVec_const_of_mem_rowStochastic hP] at h
  exact (mul_eq_right₀ hi).1 h.symm

/-- **The Neumann series of a discounted row-stochastic matrix.** For a real row-stochastic matrix
`P` and `|c| < 1`, the powers of `c • P` sum to `Ring.inverse (1 - c • P)`. -/
theorem hasSum_pow_smul_of_mem_rowStochastic {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) {c : ℝ} (hc : |c| < 1) :
    HasSum (fun k ↦ (c • P) ^ k) (Ring.inverse (1 - c • P)) := by
  open scoped Matrix.Norms.Operator in
  refine hasSum_geom_series_inverse _ ((norm_smul_le c P).trans_lt ?_)
  open scoped Matrix.Norms.Operator in
  calc ‖c‖ * ‖P‖ ≤ ‖c‖ * 1 :=
        mul_le_mul_of_nonneg_left (linfty_opNorm_le_one_of_mem_rowStochastic hP) (norm_nonneg c)
    _ < 1 := by rwa [mul_one, Real.norm_eq_abs]

end Matrix
