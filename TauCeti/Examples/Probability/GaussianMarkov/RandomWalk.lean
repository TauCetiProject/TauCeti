/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaussianMarkov.RandomWalk

/-!
# The first-order random walk: checks

* The increments of `(0, 1, 3)` are `(1, 2)`. The backward convention `x_r - x_{r+1}` changes the
  sign of `D`: the increments are `(-1, -2)`, and the precision matrix is the same.
* On two sites the precision matrix is `κ [[1, -1], [-1, 1]]`, with the eigenvalues `0` and `2 κ`;
  on one site it is the `1 × 1` zero matrix, of rank `0` and generalized determinant `1`.
* On five sites the rank is `4` and the generalized determinant is `5` for `κ = 1` and
  `80 = 2⁴ · 5` for `κ = 2`. For `κ = 1` the five eigenvalues are
  `0`, `(3 - √5) / 2 = 0.38…`, `(5 - √5) / 2 = 1.38…`, `(3 + √5) / 2 = 2.61…` and
  `(5 + √5) / 2 = 3.61…`.
* `κ ≠ 0` is needed for the rank and the generalized determinant, and `0 ≤ κ` for positive
  semidefiniteness.
-/

public section

namespace TauCeti.Examples.GaussianMarkovRandomWalk

open TauCeti Matrix Real

/-- The increments of `(0, 1, 3)` are `(1, 2)`. -/
theorem rw1Difference_two_mulVec : rw1Difference 2 *ᵥ ![0, 1, 3] = ![1, 2] := by
  funext r
  rw [rw1Difference_mulVec]
  fin_cases r <;> norm_num

/-- With the backward convention the increments of `(0, 1, 3)` are `(-1, -2)`. -/
theorem neg_rw1Difference_two_mulVec : -rw1Difference 2 *ᵥ ![0, 1, 3] = ![-1, -2] := by
  rw [neg_mulVec, rw1Difference_two_mulVec]
  simp

/-- The backward convention for the differences gives the same precision matrix. -/
theorem rw1Precision_eq_neg (n : ℕ) (κ : ℝ) :
    κ • ((-rw1Difference n)ᵀ * -rw1Difference n) = rw1Precision n κ := by
  simp [rw1Precision_def]

/-- The precision matrix on two sites. -/
theorem rw1Precision_one (κ : ℝ) : rw1Precision 1 κ = κ • !![1, -1; -1, 1] := by
  rw [rw1Precision_def]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, rw1Difference_apply]

/-- On two sites the eigenvalue for `k = 1` is `2 κ`. -/
theorem rw1_eigenvalue_one (κ : ℝ) : κ * (2 - 2 * cos (π * (1 : ℕ) / ((1 : ℕ) + 1))) = 2 * κ := by
  have h : π * (1 : ℕ) / ((1 : ℕ) + 1) = π / 2 := by norm_num
  rw [h, cos_pi_div_two]
  ring

/-- On one site the precision matrix is zero, of rank `0` and generalized determinant `1`. -/
theorem rw1Precision_zero (κ : ℝ) : rw1Precision 0 κ = 0 ∧ (rw1Precision 0 κ).rank = 0 ∧
    pseudoDet (rw1Precision 0 κ) = 1 := by
  have h : rw1Precision 0 κ = 0 := by
    ext i j
    simp [rw1Precision_def]
  exact ⟨h, by rw [h, rank_zero], by rw [h, pseudoDet_zero]⟩

/-- Five sites: rank `4`, and generalized determinants `5` for `κ = 1` and `80` for `κ = 2`. -/
theorem rw1Precision_four : (rw1Precision 4 1).rank = 4 ∧ pseudoDet (rw1Precision 4 1) = 5 ∧
    pseudoDet (rw1Precision 4 2) = 80 := by
  refine ⟨rank_rw1Precision 4 one_ne_zero, ?_, ?_⟩
  · rw [pseudoDet_rw1Precision 4 one_ne_zero]
    norm_num
  · rw [pseudoDet_rw1Precision 4 two_ne_zero]
    norm_num

/-- The eigenvalues on five sites for `κ = 1`, in increasing order. -/
theorem rw1_eigenvalue_four :
    (fun k : Fin 5 ↦ (1 : ℝ) * (2 - 2 * cos (π * (k : ℕ) / ((4 : ℕ) + 1)))) =
      ![0, (3 - √5) / 2, (5 - √5) / 2, (3 + √5) / 2, (5 + √5) / 2] := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : cos (π / 5) = (1 + √5) / 4 := cos_pi_div_five
  have h2 : cos (2 * (π / 5)) = (√5 - 1) / 4 := by
    rw [cos_two_mul, h1]
    linear_combination h5 / 8
  funext k
  fin_cases k
  · simp
  · change 1 * (2 - 2 * cos (π * ((1 : ℕ) : ℝ) / ((4 : ℕ) + 1))) = (3 - √5) / 2
    rw [show π * ((1 : ℕ) : ℝ) / ((4 : ℕ) + 1) = π / 5 by norm_num, h1]
    ring
  · change 1 * (2 - 2 * cos (π * ((2 : ℕ) : ℝ) / ((4 : ℕ) + 1))) = (5 - √5) / 2
    rw [show π * ((2 : ℕ) : ℝ) / ((4 : ℕ) + 1) = 2 * (π / 5) by norm_num; ring, h2]
    ring
  · change 1 * (2 - 2 * cos (π * ((3 : ℕ) : ℝ) / ((4 : ℕ) + 1))) = (3 + √5) / 2
    rw [show π * ((3 : ℕ) : ℝ) / ((4 : ℕ) + 1) = π - 2 * (π / 5) by norm_num; ring, cos_pi_sub, h2]
    ring
  · change 1 * (2 - 2 * cos (π * ((4 : ℕ) : ℝ) / ((4 : ℕ) + 1))) = (5 + √5) / 2
    rw [show π * ((4 : ℕ) : ℝ) / ((4 : ℕ) + 1) = π - π / 5 by norm_num; ring, cos_pi_sub, h1]
    ring

/-- For `κ = 0` the rank is `0` and the generalized determinant is `1`. For `n ≥ 1` these are not
the values `n` and `0 ^ n (n + 1)`. -/
theorem rank_and_pseudoDet_rw1Precision_zero_right (n : ℕ) :
    (rw1Precision n 0).rank = 0 ∧ pseudoDet (rw1Precision n 0) = 1 := by
  have h : rw1Precision n 0 = 0 := by rw [rw1Precision_def, zero_smul]
  rw [h]
  exact ⟨rank_zero, pseudoDet_zero⟩

/-- For `κ = -1` the precision matrix on two sites is not positive semidefinite. -/
theorem not_posSemidef_rw1Precision_neg : ¬(rw1Precision 1 (-1)).PosSemidef := fun h ↦ by
  have h0 := h.diag_nonneg (i := 0)
  norm_num [rw1Precision_one] at h0

end TauCeti.Examples.GaussianMarkovRandomWalk
