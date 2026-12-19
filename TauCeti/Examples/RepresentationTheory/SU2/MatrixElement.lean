/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.MatrixElement.Basic

/-!
# Checks for the matrix elements of `SU(2)`

Sanity checks of the matrix elements `TauCeti.SU2.matrixElement` and of the entry polynomial
`TauCeti.SU2.entrySum` in low spin, in Edmonds's convention (*Angular Momentum in Quantum
Mechanics*, §4.1): `D^j_{m'm}(g) = ⟪e_{m'}, T^j(g) e_m⟫`, conjugate linear in the first argument.
-/

public section

open TauCeti.SU2
open scoped InnerProductSpace

/-- Spin `0` is the trivial representation. -/
example (g : TauCeti.SU2) : matrixElement 0 0 0 g = 1 := by
  rw [matrixElement_eq_entrySum]
  simp [entrySum_def]

/-- `D^{1/2}_{1/2,1/2}(g) = g₀₀`. -/
example (g : TauCeti.SU2) : matrixElement 1 1 1 g = (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
  matrixElement_spinHalf 1 1 g

/-- `D^{1/2}_{1/2,1/2}(diag(e^{it}, e^{-it})) = e^{it}`. -/
example (t : ℝ) : matrixElement 1 1 1 (torusExp t) = Complex.exp (t * Complex.I) := by
  rw [matrixElement_spinHalf, coe_torusExp]
  simp

/-- Negative control: the unconjugated matrix coefficient `⟪T(g) e_m, e_{m'}⟫` at the same entry
is `e^{-it}`, not `e^{it}`. -/
example (t : ℝ) :
    ⟪unitaryModel 1 (torusExp t) (EuclideanSpace.single 1 1), EuclideanSpace.single 1 (1 : ℂ)⟫_ℂ =
      Complex.exp (-(t * Complex.I)) := by
  rw [← inner_conj_symm, ← matrixElement_def, matrixElement_spinHalf, coe_torusExp]
  simp [← Complex.exp_conj]

/-- `entrySum 1 0 0 A = A₁₁`. -/
example (A : Matrix (Fin 2) (Fin 2) ℂ) : entrySum 1 0 0 A = A 1 1 := by
  simp [entrySum_def, Finset.sum_range_succ]

/-- `entrySum 2 1 1 A = A₀₀ A₁₁ + A₀₁ A₁₀`, the entry `D^1_{00}`. -/
example (A : Matrix (Fin 2) (Fin 2) ℂ) : entrySum 2 1 1 A = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  simp [entrySum_def, Finset.sum_range_succ]
  ring

/-- Negative control: `D^1_{00}` is not the determinant `A₀₀ A₁₁ - A₀₁ A₁₀`; at
`A = [[2, 3], [5, 7]]` the two are `29` and `-1`. -/
example :
    entrySum 2 1 1 !![2, 3; 5, 7] = 29 ∧ (!![2, 3; 5, 7] : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
  constructor
  · simp [entrySum_def, Finset.sum_range_succ]
    norm_num
  · rw [Matrix.det_fin_two_of]
    norm_num
