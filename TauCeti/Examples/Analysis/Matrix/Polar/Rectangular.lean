/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.Rectangular

/-!
# Checks for the canonical polar factor of a matrix

Three computations of `Matrix.polarFactor` from a compact singular value decomposition
`A = U Σ Vᴴ`, through `Matrix.polarFactor_mul_diagonal_mul_conjTranspose`:

* `A = diag(3, 4)`: `U = V = 1` and `Σ = diag(3, 4)`, so the polar factor is `1`.
* `A = [[0, 2], [0, 0]]`, of rank one: `U = e₁` and `V = e₂` as single columns and `Σ = (2)`, so
  the polar factor is `e₁ e₂ᴴ = [[0, 1], [0, 0]]`, which vanishes on the kernel of `A`.
* `A = (i)` over `ℂ`: `U = (i)`, `V = (1)` and `Σ = (1)`, so the polar factor is `(i)`. It is
  unitary for the conjugate transpose, while with the transpose `(i)ᵀ (i) = -1`.
-/

public section

open Matrix

/-- The polar factor of `diag(3, 4)` is the identity. -/
example : (diagonal ![(3 : ℝ), 4]).polarFactor = 1 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * 1 = 1 := by
    rw [conjTranspose_one, Matrix.one_mul]
  have h := polarFactor_mul_diagonal_mul_conjTranspose h1 h1 (σ := ![3, 4])
    (fun i ↦ by fin_cases i <;> norm_num)
  simpa only [RCLike.ofReal_real_eq_id, id_eq, Matrix.one_mul, conjTranspose_one,
    Matrix.mul_one] using h

/-- The polar factor of `[[0, 2], [0, 0]]` is `[[0, 1], [0, 0]]`. -/
example : (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).polarFactor = !![0, 1; 0, 0] := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let V : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  have hU : Uᴴ * U = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hV : Vᴴ * V = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have h := polarFactor_mul_diagonal_mul_conjTranspose hU hV (σ := fun _ ↦ (2 : ℝ))
    (fun _ ↦ by norm_num)
  have hA : U * diagonal (fun _ ↦ ((2 : ℝ) : ℝ)) * Vᴴ =
      (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply]
  have hW : U * Vᴴ = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  rw [hA, hW] at h
  exact h

/-- Over `ℂ`, the polar factor of `(i)` is `(i)`, and it satisfies `(i)ᴴ (i) = 1`. -/
example : (!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ).polarFactor = !![Complex.I] ∧
    (!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * !![Complex.I] = 1 := by
  have hU : (!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * !![Complex.I] = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  refine ⟨?_, hU⟩
  have h := polarFactor_mul_diagonal_mul_conjTranspose hU
    (V := (1 : Matrix (Fin 1) (Fin 1) ℂ)) (by simp) (σ := fun _ ↦ 1) (fun _ ↦ one_pos)
  simpa using h

/-- With the transpose in place of the conjugate transpose, `(i)ᵀ (i) = -1`. -/
example : (!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ)ᵀ * !![Complex.I] = -1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]
