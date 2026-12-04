/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Riccati
import TauCeti.Analysis.ODE.DiracSystem.Constant

/-!
# The scattering functions of a constant potential

For the constant potential `q = c`, a spectral parameter `z` and `κ ≠ 0` with
`κ² = |c|² - z²`, the fundamental matrix is `M_c(t, z) = cosh(tκ) + (sinh(tκ) / κ) K` for the
constant Dirac coefficient `K` (`TauCeti.diracFundamentalMatrix_const`). Conjugating by the change
of basis and the gauge of the scattering matrix gives the scattering matrix
(`TauCeti.diracScatteringMatrix_const`) and the scattering functions in closed form
(`TauCeti.diracScatteringA_const`, `TauCeti.diracScatteringB_const`,
`TauCeti.diracScatteringRho_const`):

* `a(t, z) = e^{itz} (cosh(tκ) - iz sinh(tκ) / κ)`,
* `b(t, z) = e^{itz} c sinh(tκ) / κ`,
* `ρ(t, z) = c sinh(tκ) / (κ cosh(tκ) - iz sinh(tκ))`.

At `z = 0` and `κ = |c|` the scattering matrix is
`cosh(t|c|) + (sinh(t|c|) / |c|) [[0, conj c], [c, 0]]`
(`TauCeti.diracScatteringMatrix_const_zero`), so `a(t, 0) = cosh(t|c|)` and
`b(t, 0) = (c / |c|) sinh(t|c|)`
(`TauCeti.diracScatteringA_const_zero`, `TauCeti.diracScatteringB_const_zero`).
-/

public section

open Complex Matrix MeasureTheory Set ComplexConjugate

namespace TauCeti

/-- **The scattering matrix of a constant potential.** If `κ ≠ 0` and `κ² = |c|² - z²`, then with
`C = cosh(tκ)` and `S = sinh(tκ) / κ`, `G(t, z)` is
`[[e^{-itz} (C + iz S), e^{-itz} S conj c], [e^{itz} S c, e^{itz} (C - iz S)]]`. -/
theorem diracScatteringMatrix_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracScatteringMatrix (fun _ ↦ c) t z =
      !![exp (-I * (t * z)) * (cosh (t * κ) + I * z * (sinh (t * κ) / κ)),
          exp (-I * (t * z)) * (sinh (t * κ) / κ) * conj c;
        exp (I * (t * z)) * (sinh (t * κ) / κ) * c,
          exp (I * (t * z)) * (cosh (t * κ) - I * z * (sinh (t * κ) / κ))] := by
  rw [diracScatteringMatrix_eq_mul_diracFundamentalMatrix_mul continuousOn_const.integrableOn_uIcc,
    diracFundamentalMatrix_const c z hκ hκ2 t, diracCoeff_def]
  generalize cosh (t * κ) = C
  generalize sinh (t * κ) / κ = S
  generalize exp (-I * (t * z)) = e₁
  generalize exp (I * (t * z)) = e₂
  have hc : (c.re : ℂ) + c.im * I = c := re_add_im c
  have hcc : (c.re : ℂ) - c.im * I = conj c := by apply Complex.ext <;> simp
  rw [Matrix.one_fin_two]
  simp only [Matrix.smul_of, smul_cons, smul_eq_mul, Matrix.smul_empty, of_add_of, cons_add_cons,
    empty_add_empty, Matrix.mul_fin_two, mul_one, mul_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val_zero, cons_val_one]
  · linear_combination (e₁ * S * c.re - e₁ * C) / 2 * I_sq
  · linear_combination (e₁ * C - e₁ * S * c.re) / 2 * I_sq + e₁ * S * hcc
  · linear_combination (e₂ * C - e₂ * S * c.re) / 2 * I_sq + e₂ * S * hc
  · linear_combination (e₂ * S * c.re - e₂ * C) / 2 * I_sq

/-- **The transmission function of a constant potential**:
`a(t, z) = e^{itz} (cosh(tκ) - iz sinh(tκ) / κ)` for `κ ≠ 0` with `κ² = |c|² - z²`. -/
theorem diracScatteringA_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracScatteringA (fun _ ↦ c) t z =
      exp (I * (t * z)) * (cosh (t * κ) - I * z * (sinh (t * κ) / κ)) := by
  rw [diracScatteringA_def, diracScatteringMatrix_const c z hκ hκ2]
  simp

/-- **The reflection numerator of a constant potential**: `b(t, z) = e^{itz} c sinh(tκ) / κ` for
`κ ≠ 0` with `κ² = |c|² - z²`. -/
theorem diracScatteringB_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracScatteringB (fun _ ↦ c) t z = exp (I * (t * z)) * (sinh (t * κ) / κ) * c := by
  rw [diracScatteringB_def, diracScatteringMatrix_const c z hκ hκ2]
  simp

/-- **The reflection coefficient of a constant potential**:
`ρ(t, z) = c sinh(tκ) / (κ cosh(tκ) - iz sinh(tκ))` for `κ ≠ 0` with `κ² = |c|² - z²`. -/
theorem diracScatteringRho_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracScatteringRho (fun _ ↦ c) t z =
      c * sinh (t * κ) / (κ * cosh (t * κ) - I * z * sinh (t * κ)) := by
  rw [diracScatteringRho_def, diracScatteringA_const c z hκ hκ2, diracScatteringB_const c z hκ hκ2,
    mul_assoc, mul_div_mul_left _ _ (exp_ne_zero _)]
  field_simp

/-- **Constant potentials at `z = 0`.** For the constant potential `q = c`, the scattering matrix
at `z = 0` is `G(t, 0) = cosh(t|c|) + (sinh(t|c|) / |c|) [[0, conj c], [c, 0]]`. -/
theorem diracScatteringMatrix_const_zero (c : ℂ) (t : ℝ) :
    diracScatteringMatrix (fun _ ↦ c) t 0 =
      (Real.cosh (t * ‖c‖) : ℂ) • 1 + (Real.sinh (t * ‖c‖) / ‖c‖ : ℂ) • !![0, conj c; c, 0] := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [← Pi.zero_def]
  rw [diracScatteringMatrix_const c 0 (κ := ‖c‖) (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    (by ring)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Constant potentials at `z = 0`.** For the constant potential `q = c`, `a(t, 0) = cosh(t|c|)`.
-/
theorem diracScatteringA_const_zero (c : ℂ) (t : ℝ) :
    diracScatteringA (fun _ ↦ c) t 0 = Real.cosh (t * ‖c‖) := by
  rw [diracScatteringA_def, diracScatteringMatrix_const_zero]
  simp

/-- **Constant potentials at `z = 0`.** For the constant potential `q = c`,
`b(t, 0) = (c / |c|) sinh(t|c|)`. -/
theorem diracScatteringB_const_zero (c : ℂ) (t : ℝ) :
    diracScatteringB (fun _ ↦ c) t 0 = c / ‖c‖ * Real.sinh (t * ‖c‖) := by
  rw [diracScatteringB_def, diracScatteringMatrix_const_zero]
  simp [div_mul_comm]

end TauCeti
