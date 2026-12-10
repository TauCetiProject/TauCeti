/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.RungeKutta.StabilityFunction
public import TauCeti.Examples.Analysis.ODE.RungeKutta.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Checks for the stability function

* A tableau with no stages has `R = 1`.
* The explicit Euler method has `R z = 1 + z` and Heun's method `R z = 1 + z + z ^ 2 / 2`
  (`TauCeti.ButcherTableau.stabilityFunction_explicitEuler`,
  `TauCeti.ButcherTableau.stabilityFunction_heun`).
* The explicit tableau `A = (0, 0; 1, 0)`, `b = (1, 0)` has weights summing to `1` and
  `R z = 1 + z`: the coefficient of `z ^ 2` is `bᵀ A 𝟙 = 0`.
* The implicit Euler tableau `TauCeti.Examples.ButcherTableau.implicitOne`, with `A = (1)`,
  `b = (1)`, `c = (1)`, has `R z = 1 / (1 - z)` for `z ≠ 1`, and the junk value `R 1 = 1`, where
  `det (1 - z A) = 0`. On the test equation `y' = λ y` on `ℂ` its step is `y / (1 - h λ)`.
* On the harmonic oscillator `u' = -i u`, one step of the explicit Euler method multiplies
  `‖u‖ ^ 2` by `‖R (-i h)‖ ^ 2 = 1 + h ^ 2`.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau Matrix

/-- A tableau with no stages has stability function `1`. -/
theorem stabilityFunction_of_zero (T : ButcherTableau 0) (z : ℂ) : T.stabilityFunction z = 1 := by
  simp [stabilityFunction_def]

example (z : ℂ) : explicitEuler.stabilityFunction z = 1 + z := by simp

example (z : ℂ) : heun.stabilityFunction z = 1 + z + z ^ 2 / 2 := stabilityFunction_heun z

/-- An explicit tableau with weights summing to `1` whose stability function has no `z ^ 2` term. -/
noncomputable def eulerFirstRow : ButcherTableau 2 := ⟨!![0, 0; 1, 0], ![1, 0], ![0, 1]⟩

/-- The tableau `A = (0, 0; 1, 0)`, `b = (1, 0)` has `R z = 1 + z`. -/
theorem stabilityFunction_eulerFirstRow (z : ℂ) : eulerFirstRow.stabilityFunction z = 1 + z := by
  have hT : eulerFirstRow.IsExplicit := isExplicit_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [eulerFirstRow]
  rw [stabilityFunction_eq_of_isExplicit hT]
  simp [eulerFirstRow, Finset.sum_range_succ, dotProduct, mulVec, Fin.sum_univ_two]

/-! ### The implicit Euler method -/

/-- For the implicit Euler tableau, `det (1 - z A) = 1 - z`. -/
theorem det_one_sub_smul_implicitOne (z : ℂ) :
    (1 - z • implicitOne.A.map ((↑) : ℝ → ℂ)).det = 1 - z := by
  simp [det_unique]

/-- The implicit Euler tableau has `R z = 1 / (1 - z)` for `z ≠ 1`. -/
theorem stabilityFunction_implicitOne {z : ℂ} (hz : z ≠ 1) :
    implicitOne.stabilityFunction z = 1 / (1 - z) := by
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [stabilityFunction_eq_of_forall_eq (u := fun _ ↦ 1 / (1 - z))
    (by rwa [det_one_sub_smul_implicitOne]) fun i ↦ by simp; field_simp; ring]
  simp
  field_simp
  ring

/-- At `z = 1`, where `det (1 - z A) = 0`, the implicit Euler tableau has the junk value
`R 1 = 1`. -/
theorem stabilityFunction_implicitOne_one : implicitOne.stabilityFunction 1 = 1 :=
  stabilityFunction_of_det_eq_zero _ (by rw [det_one_sub_smul_implicitOne, sub_self])

/-- On the test equation `y' = λ y` on `ℂ` with `h λ ≠ 1`, one step of the implicit Euler method
is `y / (1 - h λ)`. -/
example {lam y : ℂ} {t h : ℝ} (hhl : (h : ℂ) * lam ≠ 1) :
    y + h • implicitOne.increment (fun _ u ↦ lam • u) t y h = y / (1 - h * lam) := by
  rw [add_smul_increment_eq_stabilityFunction_smul
      (by rw [det_one_sub_smul_implicitOne]; exact sub_ne_zero.mpr hhl.symm),
    stabilityFunction_implicitOne hhl, smul_eq_mul]
  ring

/-! ### The harmonic oscillator -/

/-- On `u' = -i u`, one step of size `h` of the explicit Euler method multiplies `‖u‖ ^ 2` by
`‖R (-i h)‖ ^ 2 = 1 + h ^ 2`. -/
theorem norm_stabilityFunction_explicitEuler_sq (h : ℝ) :
    ‖explicitEuler.stabilityFunction (h * -Complex.I)‖ ^ 2 = 1 + h ^ 2 := by
  rw [stabilityFunction_explicitEuler, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

end TauCeti.Examples.ButcherTableau
