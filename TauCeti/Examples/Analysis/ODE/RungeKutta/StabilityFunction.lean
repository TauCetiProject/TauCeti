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
public import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability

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
* The two-stage Gauss tableau has `R z = (1 + z / 2 + z ^ 2 / 12) / (1 - z / 2 + z ^ 2 / 12)` where
  the denominator does not vanish.
* The explicit Euler method has `‖R (-i h)‖ ^ 2 = 1 + h ^ 2`, the energy factor of one step on
  the harmonic oscillator `u' = -i u`. For Heun's method the factor is `1 + h ^ 4 / 4`, and for the
  classical Runge–Kutta method `1 - h ^ 6 / 72 + h ^ 8 / 576`, which is less than `1` for
  `0 < h < 2 √2`. For the implicit Euler method it is `1 / (1 + h ^ 2)`, and for the implicit
  midpoint method, the trapezoidal rule and the two-stage Gauss method it is `1`.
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
  rw [add_smul_increment_eq_stabilityFunction_smul, stabilityFunction_implicitEuler hhl,
    smul_eq_mul, div_eq_inv_mul]

/-! ### The two-stage Gauss method -/

/-- For the two-stage Gauss tableau, `det (1 - z A) = 1 - z / 2 + z ^ 2 / 12`. -/
theorem det_one_sub_smul_gaussLegendre (z : ℂ) :
    (1 - z • gaussLegendre.A.map ((↑) : ℝ → ℂ)).det = 1 - z / 2 + z ^ 2 / 12 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [det_fin_two]
  linear_combination z ^ 2 / 36 * h3

/-- The two-stage Gauss method has the stability function
`R z = (1 + z / 2 + z ^ 2 / 12) / (1 - z / 2 + z ^ 2 / 12)` where the denominator does not
vanish. -/
theorem stabilityFunction_gaussLegendre {z : ℂ} (hz : 1 - z / 2 + z ^ 2 / 12 ≠ 0) :
    gaussLegendre.stabilityFunction z =
      (1 + z / 2 + z ^ 2 / 12) / (1 - z / 2 + z ^ 2 / 12) := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [stabilityFunction_eq_det_div (by rwa [det_one_sub_smul_gaussLegendre]),
    det_one_sub_smul_gaussLegendre]
  congr 1
  simp [det_fin_two, vecMulVec_apply]
  linear_combination z ^ 2 / 36 * h3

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

/-- The implicit Euler stability function satisfies `‖R (-i h)‖ ^ 2 = (1 + h ^ 2)⁻¹`. -/
theorem norm_stabilityFunction_implicitEuler_sq (h : ℝ) :
    ‖implicitEuler.stabilityFunction (h * -Complex.I)‖ ^ 2 = (1 + h ^ 2)⁻¹ := by
  rw [stabilityFunction_implicitEuler fun hz ↦ by simpa using congrArg Complex.re hz, norm_inv,
    inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- For the two-stage Gauss tableau `det (1 + i h A)` does not vanish. -/
theorem det_one_sub_smul_gaussLegendre_ne_zero (h : ℝ) :
    (1 - (h * -Complex.I) • gaussLegendre.A.map ((↑) : ℝ → ℂ)).det ≠ 0 := fun h0 ↦ by
  rw [det_one_sub_smul_gaussLegendre] at h0
  have him : h = 0 := by simpa [pow_two] using congrArg Complex.im h0
  simp [him] at h0

/-- The implicit midpoint stability function satisfies `‖R (-i h)‖ = 1`. The trapezoidal rule has
the same stability function (`TauCeti.stabilityFunction_trapezoid`). -/
theorem norm_stabilityFunction_implicitMidpoint (h : ℝ) :
    ‖implicitMidpoint.stabilityFunction (h * -Complex.I)‖ = 1 := by
  have hconj : 1 + h * -Complex.I / 2 = starRingEnd ℂ (1 - h * -Complex.I / 2) := by
    simp [map_ofNat, neg_div]
  rw [stabilityFunction_implicitMidpoint fun hz ↦ by simpa using congrArg Complex.re hz, norm_div,
    hconj, Complex.norm_conj, div_self]
  exact norm_ne_zero_iff.2 fun h0 ↦ by simpa using congrArg Complex.re h0

/-- The stability function of the two-stage Gauss method satisfies `‖R (-i h)‖ = 1`. -/
theorem norm_stabilityFunction_gaussLegendre (h : ℝ) :
    ‖gaussLegendre.stabilityFunction (h * -Complex.I)‖ = 1 := by
  have hden := det_one_sub_smul_gaussLegendre_ne_zero h
  rw [det_one_sub_smul_gaussLegendre] at hden
  have hconj : 1 + h * -Complex.I / 2 + (h * -Complex.I) ^ 2 / 12 =
      starRingEnd ℂ (1 - h * -Complex.I / 2 + (h * -Complex.I) ^ 2 / 12) := by
    simp [map_ofNat, neg_div]
  rw [stabilityFunction_gaussLegendre hden, norm_div, hconj, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 hden)]

end TauCeti.Examples.ButcherTableau
