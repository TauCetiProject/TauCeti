/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.RungeKutta.LinearStability

/-!
# Checks for stability regions, A-stability and L-stability

* `z = -2` lies in the stability region of the explicit Euler method and `z = -21/10` does not.
  Heun's method has `R (-2) = 1` and `R (-21/10) = 221/200`.
* `z = 1` is not in the stability region of the implicit Euler method, because `det (1 - A) = 0`,
  although the junk value `R 1 = 1` has norm `1`: without the determinant condition the region
  would contain it. The implicit Euler method has `R (-1) = 1/2` and `R (1/2) = 2`.
* The tableau `A = (1, 0; 0, -1)`, `b = (1, 0)` has `det (1 - z A) = (1 - z) (1 + z)`, which
  vanishes at `z = -1`, so it is not A-stable, although its stability function is `(1 - z)⁻¹`
  away from `z = ±1`, like that of the implicit Euler method.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau Matrix

/-! ### The explicit Euler and Heun methods -/

example : (-2 : ℂ) ∈ explicitEuler.stabilityRegion := by
  rw [stabilityRegion_explicitEuler, Metric.mem_closedBall, dist_eq_norm]
  norm_num

example : (-21 / 10 : ℂ) ∉ explicitEuler.stabilityRegion := by
  rw [stabilityRegion_explicitEuler, Metric.mem_closedBall, dist_eq_norm]
  norm_num

example : heun.stabilityFunction (-2) = 1 := by
  norm_num

example : heun.stabilityFunction (-21 / 10) = 221 / 200 := by
  norm_num

/-! ### The implicit Euler method -/

/-- The point `1` is not in the stability region of the implicit Euler method, although the junk
value of the stability function there has norm `1`. -/
example : (1 : ℂ) ∉ implicitEuler.stabilityRegion ∧ ‖implicitEuler.stabilityFunction 1‖ = 1 := by
  simp [mem_stabilityRegion_iff]

example : implicitEuler.stabilityFunction (-1) = 1 / 2 := by
  rw [stabilityFunction_implicitEuler (by norm_num)]
  norm_num

example : implicitEuler.stabilityFunction (1 / 2) = 2 := by
  rw [stabilityFunction_implicitEuler (by norm_num)]
  norm_num

/-! ### The determinant condition -/

/-- The tableau `A = (1, 0; 0, -1)`, `b = (1, 0)`, `c = (1, -1)`. -/
noncomputable def diagonalOneNegOne : TauCeti.ButcherTableau 2 :=
  ⟨!![1, 0; 0, -1], ![1, 0], ![1, -1]⟩

/-- `det (1 - z A) = (1 - z) (1 + z)` for the tableau `A = (1, 0; 0, -1)`. -/
theorem det_one_sub_smul_diagonalOneNegOne (z : ℂ) :
    (1 - z • diagonalOneNegOne.A.map ((↑) : ℝ → ℂ)).det = (1 - z) * (1 + z) := by
  simp [diagonalOneNegOne, det_fin_two]

/-- Away from `z = ±1` the tableau `A = (1, 0; 0, -1)`, `b = (1, 0)` has the stability function
`(1 - z)⁻¹` of the implicit Euler method. -/
example {z : ℂ} (hz : (1 - z) * (1 + z) ≠ 0) :
    diagonalOneNegOne.stabilityFunction z = (1 - z)⁻¹ := by
  have h₁ : 1 - z ≠ 0 := left_ne_zero_of_mul hz
  have h₂ : 1 + z ≠ 0 := right_ne_zero_of_mul hz
  rw [stabilityFunction_eq_of_forall_eq (u := ![(1 - z)⁻¹, (1 + z)⁻¹])
    (by rwa [det_one_sub_smul_diagonalOneNegOne]) fun i ↦ by
      fin_cases i <;> simp [diagonalOneNegOne, Fin.sum_univ_two] <;> field_simp <;> ring]
  simp [diagonalOneNegOne, Fin.sum_univ_two]
  field_simp
  ring

/-- The tableau `A = (1, 0; 0, -1)`, `b = (1, 0)` is not A-stable: at `z = -1` the matrix
`1 - z A` is singular. -/
example : ¬diagonalOneNegOne.IsAStable := fun h ↦
  (mem_stabilityRegion_iff.mp (isAStable_iff.mp h (-1) (by norm_num))).1
    (by rw [det_one_sub_smul_diagonalOneNegOne]; norm_num)

end TauCeti.Examples.ButcherTableau
