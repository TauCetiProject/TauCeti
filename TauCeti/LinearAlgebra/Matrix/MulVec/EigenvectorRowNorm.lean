/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Row-norm estimates for eigenvectors of a matrix

Let `A` be a square matrix over a seminormed ring `K` with multiplicative norm, and let
`A *ᵥ x = μ • x`. Row `p` of this equation gives
`(μ - A p p) * x p = ∑ k ∈ univ.erase p, A p k * x k`, so
`‖μ - A p p‖ * ‖x p‖ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖`. These estimates are the common
step of the Geršgorin, Brauer and Brualdi eigenvalue inclusion theorems.

## Main statements

* `Matrix.sum_erase_norm_mul_of_single` evaluates a weighted off-diagonal row sum with
  at most one contributing entry over any seminormed additive group.
* `Matrix.norm_sub_diag_mul_le_of_mulVec_eq_smul`: Geršgorin-type row-norm estimate for an
  eigenvector `A *ᵥ x = μ • x`.
* `Matrix.norm_sub_diag_mul_le_mul_of_mulVec_eq_smul`: the same estimate with the entries of `x`
  at the nonzero off-diagonal entries of the row bounded by `M`.

## References

* R. S. Varga, *Geršgorin-type eigenvalue inclusion theorems and their sharpness*,
  Electron. Trans. Numer. Anal. 12 (2001), 113–133.
-/

public section

open Finset

namespace Matrix

/-- If only column `k` can contribute off the diagonal in row `i`, the weighted sum of
off-diagonal norms reduces to that term. -/
theorem sum_erase_norm_mul_of_single {n K : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddGroup K] {A : Matrix n n K} {i k : n} (hk : k ≠ i)
    (hA : ∀ j, j ≠ i → j ≠ k → A i j = 0) (x : n → ℝ) :
    ∑ j ∈ univ.erase i, ‖A i j‖ * x j = ‖A i k‖ * x k := by
  refine sum_eq_single_of_mem k (mem_erase.mpr ⟨hk, mem_univ _⟩) ?_
  intro j hj hji
  simp [hA j (ne_of_mem_erase hj) hji]

section SeminormedRing

variable {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedRing K] [NormMulClass K]

/-- Row-norm estimate for an eigenvector `A *ᵥ x = μ • x`: in every row `p`,
`‖μ - A p p‖ * ‖x p‖ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖`. -/
theorem norm_sub_diag_mul_le_of_mulVec_eq_smul {A : Matrix n n K} {μ : K} {x : n → K}
    (hx : A *ᵥ x = μ • x) (p : n) :
    ‖μ - A p p‖ * ‖x p‖ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖ := by
  have hrow : (μ - A p p) * x p = ∑ k ∈ univ.erase p, A p k * x k := by
    rw [sum_erase_eq_sub (mem_univ p), sub_mul]
    have hp : ∑ k, A p k * x k = μ * x p := by
      simpa only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] using congrFun hx p
    rw [hp]
  calc
    ‖μ - A p p‖ * ‖x p‖ = ‖∑ k ∈ univ.erase p, A p k * x k‖ := by rw [← norm_mul, hrow]
    _ ≤ ∑ k ∈ univ.erase p, ‖A p k‖ * ‖x k‖ := by
      simpa only [norm_mul] using norm_sum_le (univ.erase p) fun k ↦ A p k * x k

/-- Row-norm estimate for an eigenvector `A *ᵥ x = μ • x`: if `‖x k‖ ≤ M` for every `k ≠ p`
with `A p k ≠ 0`, then `‖μ - A p p‖ * ‖x p‖ ≤ r p * M`, where
`r p = ∑ k ∈ univ.erase p, ‖A p k‖` is the deleted row sum of row `p`. -/
theorem norm_sub_diag_mul_le_mul_of_mulVec_eq_smul {A : Matrix n n K} {μ : K} {x : n → K}
    (hx : A *ᵥ x = μ • x) (p : n) {M : ℝ} (hM : ∀ k ≠ p, A p k ≠ 0 → ‖x k‖ ≤ M) :
    ‖μ - A p p‖ * ‖x p‖ ≤ (∑ k ∈ univ.erase p, ‖A p k‖) * M := by
  rw [sum_mul]
  refine (norm_sub_diag_mul_le_of_mulVec_eq_smul hx p).trans (sum_le_sum fun k hk ↦ ?_)
  by_cases hA : A p k = 0
  · simp [hA]
  · exact mul_le_mul_of_nonneg_left (hM k (ne_of_mem_erase hk) hA) (norm_nonneg _)

end SeminormedRing

end Matrix
