/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Eigenvalue.UnshiftedConvergence

/-!
# The unshifted QR algorithm on two matrices of order two

The matrix `!![1, 2; 3, 0]` has the eigenvalues `3` and `-2`, and the first entry of the inverse of
its eigenvector matrix is `3 / 5`, so the diagonal of every QR iteration started at it tends to
`(3, -2)`.

The matrix `!![-2, 1; 0, 3]` has the same eigenvalues, but the first entry of the inverse of its
eigenvector matrix is `0`. It is a fixed point of the iteration with unitary factors `1`, and its
diagonal stays `(-2, 3)`: the hypothesis on the leading minors cannot be dropped.
-/

open Matrix Filter Topology TauCeti

-- The eigenvalues `3` and `-2` appear on the diagonal in this order.
example {B Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsQRIteration !![1, 2; 3, 0] B Q R) :
    Tendsto (fun k ↦ B k 0 0) atTop (𝓝 3) ∧ Tendsto (fun k ↦ B k 1 1) atTop (𝓝 (-2)) ∧
      Tendsto (fun k ↦ B k 1 0) atTop (𝓝 0) := by
  have hd : StrictAnti fun i ↦ ‖(![3, -2] : Fin 2 → ℝ) i‖ := by
    refine Fin.strictAnti_iff_succ_lt.mpr fun i ↦ ?_
    fin_cases i
    norm_num
  have hinv : (!![1, 2; 1, -3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![3 / 5, 2 / 5; 1 / 5, -1 / 5] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hdiag, hlow⟩ := h.tendsto_diag_and_tendsto_below (X := !![1, 2; 1, -3])
    hd (by norm_num [det_fin_two]) (by
      rw [hinv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal]) (fun k hk ↦ by
      rw [hinv]
      interval_cases k <;> simp)
  exact ⟨by simpa using hdiag 0, by simpa using hdiag 1, hlow 1 0 (by decide)⟩

-- Without the hypothesis on the leading minors the order can be different.
example : ∃ B Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ, IsQRIteration !![-2, 1; 0, 3] B Q R ∧
    ¬ Tendsto (fun k ↦ B k 0 0) atTop (𝓝 3) := by
  refine ⟨fun _ ↦ !![-2, 1; 0, 3], fun _ ↦ 1, fun _ ↦ !![-2, 1; 0, 3],
    ⟨rfl, fun _ ↦ one_mem _, fun _ i j hij ↦ ?_, fun _ ↦ (Matrix.one_mul _).symm,
      fun _ ↦ (Matrix.mul_one _).symm⟩, fun h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have h3 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at h3
