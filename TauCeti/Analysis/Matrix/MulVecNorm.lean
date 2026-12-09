/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Entrywise norms of eigenvectors of dominated matrices

Let `A` be a square matrix over a normed field and `B` a real square matrix dominating it entrywise,
`‖A i j‖ ≤ B i j`. If `A z = μ z`, then the triangle inequality in each row gives
`‖μ‖ ‖z‖ ≤ B ‖z‖` entrywise, where `‖z‖` is the real vector of norms of the entries of `z`.
Comparison theorems for nonnegative real matrices, such as the Collatz–Wielandt bound of
Perron–Frobenius theory, then control the eigenvalues of `A` through this real inequality. The main
case is an entrywise nonnegative real matrix `A`, viewed as a complex matrix and dominated by
itself.

## Main results

* `Matrix.norm_smul_le_mulVec_norm_of_norm_le`: `‖μ‖ ‖z‖ ≤ B ‖z‖` entrywise for an eigenvector `z`
  of a matrix `A` with `‖A i j‖ ≤ B i j`.
* `Matrix.norm_map_ofReal_apply_of_nonneg`: a nonnegative entry of a real matrix is the norm of
  the corresponding complex entry, so an entrywise nonnegative real matrix dominates itself viewed
  as a complex matrix.
* `Matrix.norm_smul_le_mulVec_norm`: `‖μ‖ ‖z‖ ≤ A ‖z‖` entrywise for a complex eigenvector `z` of
  an entrywise nonnegative real matrix `A`.
-/

public section

open scoped Matrix

namespace Matrix

variable {n : Type*} [Fintype n]

/-- If a real matrix `B` dominates a matrix `A` over a normed field entrywise, `‖A i j‖ ≤ B i j`,
and `z` is an eigenvector of `A` for `μ`, then the norms of the entries of `z` satisfy
`‖μ‖ ‖z‖ ≤ B ‖z‖`, by the triangle inequality. -/
theorem norm_smul_le_mulVec_norm_of_norm_le {𝕜 : Type*} [NormedField 𝕜] {A : Matrix n n 𝕜}
    {B : Matrix n n ℝ} (hAB : ∀ i j, ‖A i j‖ ≤ B i j) {μ : 𝕜} {z : n → 𝕜}
    (hAz : A *ᵥ z = μ • z) : ‖μ‖ • (fun i => ‖z i‖) ≤ B *ᵥ fun i => ‖z i‖ := by
  intro i
  calc ‖μ‖ * ‖z i‖ = ‖(A *ᵥ z) i‖ := by simp [hAz]
    _ ≤ ∑ j, ‖A i j * z j‖ := norm_sum_le _ _
    _ ≤ (B *ᵥ fun i => ‖z i‖) i := by
      simp only [mulVec, dotProduct, norm_mul]
      gcongr with j
      exact hAB i j

/-- A nonnegative entry of a real matrix is the norm of the corresponding entry of the matrix viewed
as a complex matrix. -/
theorem norm_map_ofReal_apply_of_nonneg {ι κ : Type*} (A : Matrix ι κ ℝ) {i : ι} {j : κ}
    (h : 0 ≤ A i j) : ‖A.map ((↑) : ℝ → ℂ) i j‖ = A i j := by
  rw [map_apply, Complex.norm_of_nonneg h]

/-- For an entrywise nonnegative real matrix `A` and a complex eigenvector `z` for `μ`, the moduli
of the entries of `z` satisfy `‖μ‖ ‖z‖ ≤ A ‖z‖`, by the triangle inequality. -/
theorem norm_smul_le_mulVec_norm {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {μ : ℂ} {z : n → ℂ}
    (hAz : A.map (↑) *ᵥ z = μ • z) : ‖μ‖ • (fun i => ‖z i‖) ≤ A *ᵥ fun i => ‖z i‖ :=
  norm_smul_le_mulVec_norm_of_norm_le (fun _ _ => (A.norm_map_ofReal_apply_of_nonneg (hA _ _)).le)
    hAz

end Matrix
