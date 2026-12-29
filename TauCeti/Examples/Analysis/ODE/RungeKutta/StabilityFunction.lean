/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.RungeKutta.ClassicalRK4
public import TauCeti.Analysis.ODE.RungeKutta.LinearStability
public import TauCeti.Analysis.ODE.RungeKutta.SecondOrder

/-!
# Checks for the stability function

* A tableau with no stages has `R = 1`.
* The explicit Euler method has `R z = 1 + z`, Heun's method and the explicit midpoint method
  `R z = 1 + z + z ^ 2 / 2`, and the classical Runge–Kutta method
  `R z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24`
  (`TauCeti.ButcherTableau.stabilityFunction_explicitEuler`,
  `TauCeti.ButcherTableau.stabilityFunction_heun`,
  `TauCeti.ButcherTableau.stabilityFunction_explicitMidpoint`,
  `TauCeti.ButcherTableau.stabilityFunction_rk4`).
* The explicit tableau `TauCeti.ButcherTableau.heunEulerPair.lower`, with `A = (0, 0; 1, 0)` and
  `b = (1, 0)`, has `R z = 1 + z`: the coefficient of `z ^ 2` is `bᵀ A 𝟙 = 0`.
* The implicit Euler tableau `TauCeti.implicitEuler`, with `A = (1)`,
  `b = (1)`, `c = (1)`, has `R z = (1 - z)⁻¹` for `z ≠ 1`, and the junk value `R 1 = 1`, where
  `det (1 - z A) = 0` (`TauCeti.stabilityFunction_implicitEuler`,
  `TauCeti.stabilityFunction_implicitEuler_one`). On the test equation `y' = λ y` on `ℂ` its step
  is `y / (1 - h λ)` for `h λ ≠ 1`.
* The explicit Euler method has `‖R (-i h)‖ ^ 2 = 1 + h ^ 2`, the energy factor of one step on
  the harmonic oscillator `u' = -i u`. For Heun's method the factor is `1 + h ^ 4 / 4`, and for the
  classical Runge–Kutta method `1 - h ^ 6 / 72 + h ^ 8 / 576`, which is less than `1` for
  `0 < h < 2 √2`.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau Matrix

/-- A tableau with no stages has stability function `1`. -/
theorem stabilityFunction_of_zero (T : ButcherTableau 0) (z : ℂ) : T.stabilityFunction z = 1 := by
  simp [stabilityFunction_def]

example (z : ℂ) : explicitEuler.stabilityFunction z = 1 + z := by simp

example (z : ℂ) : heun.stabilityFunction z = 1 + z + z ^ 2 / 2 := by simp

example (z : ℂ) : explicitMidpoint.stabilityFunction z = 1 + z + z ^ 2 / 2 := by simp

example (z : ℂ) : rk4.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by simp

/-- The lower tableau of the Heun–Euler pair, `A = (0, 0; 1, 0)` and `b = (1, 0)`, has
`R z = 1 + z`. -/
theorem stabilityFunction_heunEulerPair_lower (z : ℂ) :
    heunEulerPair.lower.stabilityFunction z = 1 + z := by
  rw [stabilityFunction_eq_of_isExplicit heunEulerPair.lower_isExplicit]
  simp [heun_A, heunEulerPair_lowerWeights, Finset.sum_range_succ, dotProduct, mulVec,
    Fin.sum_univ_two]

/-! ### The implicit Euler method -/

/-- On the test equation `y' = λ y` on `ℂ` with `h λ ≠ 1`, one step of the implicit Euler method
is `y / (1 - h λ)`. -/
example {lam y : ℂ} {t h : ℝ} (hhl : (h : ℂ) * lam ≠ 1) :
    y + h • implicitEuler.increment (fun _ u ↦ lam • u) t y h = y / (1 - h * lam) := by
  rw [add_smul_increment_eq_stabilityFunction_smul
      (by rw [det_one_sub_smul_implicitEuler]; exact sub_ne_zero.mpr hhl.symm),
    stabilityFunction_implicitEuler hhl, smul_eq_mul, div_eq_inv_mul]

/-! ### The harmonic oscillator -/

/-- The explicit Euler stability function satisfies `‖R (-i h)‖ ^ 2 = 1 + h ^ 2`, the energy factor
of one step on `u' = -i u`. -/
theorem norm_stabilityFunction_explicitEuler_sq (h : ℝ) :
    ‖explicitEuler.stabilityFunction (h * -Complex.I)‖ ^ 2 = 1 + h ^ 2 := by
  rw [stabilityFunction_explicitEuler, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- Heun's stability function satisfies `‖R (-i h)‖ ^ 2 = 1 + h ^ 4 / 4`. -/
theorem norm_stabilityFunction_heun_sq (h : ℝ) :
    ‖heun.stabilityFunction (h * -Complex.I)‖ ^ 2 = 1 + h ^ 4 / 4 := by
  rw [stabilityFunction_heun, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]
  ring

/-- The stability function of the classical Runge–Kutta method satisfies
`‖R (-i h)‖ ^ 2 = 1 - h ^ 6 / 72 + h ^ 8 / 576`. -/
theorem norm_stabilityFunction_rk4_sq (h : ℝ) :
    ‖rk4.stabilityFunction (h * -Complex.I)‖ ^ 2 = 1 - h ^ 6 / 72 + h ^ 8 / 576 := by
  rw [stabilityFunction_rk4, Complex.sq_norm, Complex.normSq_apply]
  simp [pow_succ]
  ring

end TauCeti.Examples.ButcherTableau
