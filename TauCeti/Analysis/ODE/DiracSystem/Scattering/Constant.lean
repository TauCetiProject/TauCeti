/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Riccati
import TauCeti.Analysis.ODE.Propagator.CoshSinh

/-!
# The scattering functions of a constant potential

For the constant potential `q = c` and a spectral parameter `z`, the Dirac coefficient `K`
(`TauCeti.diracCoeff`) is constant in time and squares to the scalar `|c|² - z²`
(`TauCeti.diracCoeff_const_mul_self`). So for `κ ≠ 0` with `κ² = |c|² - z²` the fundamental matrix
is `M_c(t, z) = cosh(tκ) + (sinh(tκ) / κ) K` (`TauCeti.diracFundamentalMatrix_const`), and for
`z² = |c|²` it is `1 + t K` (`TauCeti.diracFundamentalMatrix_const_of_sq_eq`). Conjugating by the
change of basis and the gauge of the scattering matrix gives the scattering functions in closed
form (`TauCeti.diracScatteringA_const`, `TauCeti.diracScatteringB_const`,
`TauCeti.diracScatteringRho_const`):

* `a(t, z) = e^{itz} (cosh(tκ) - iz sinh(tκ) / κ)`,
* `b(t, z) = e^{itz} c sinh(tκ) / κ`,
* `ρ(t, z) = c sinh(tκ) / (κ cosh(tκ) - iz sinh(tκ))`.

At `z = 0` and `κ = |c|` these are `TauCeti.diracScatteringA_const_zero` and
`TauCeti.diracScatteringB_const_zero`.
-/

public section

open Complex Matrix MeasureTheory Set ComplexConjugate

namespace TauCeti

/-- For a constant potential the Dirac coefficient squares to the scalar `|c|² - z²`. -/
theorem diracCoeff_const_mul_self (c z : ℂ) (s : ℝ) :
    diracCoeff (fun _ ↦ c) z s * diracCoeff (fun _ ↦ c) z s = ((‖c‖ : ℂ) ^ 2 - z ^ 2) • 1 := by
  have h : (‖c‖ : ℂ) ^ 2 = (c.re : ℂ) ^ 2 + (c.im : ℂ) ^ 2 := by
    rw [← ofReal_pow, Complex.sq_norm, normSq_apply]
    push_cast
    ring
  rw [h, diracCoeff_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- For a constant potential the Dirac coefficient does not depend on the time. -/
theorem diracCoeff_const_apply (c z : ℂ) (s : ℝ) :
    diracCoeff (fun _ ↦ c) z s = diracCoeff (fun _ ↦ c) z 0 := by
  simp only [diracCoeff_def]

/-- **The fundamental matrix of a constant potential.** If `κ ≠ 0` and `κ² = |c|² - z²`, then
`M_c(t, z) = cosh(tκ) + (sinh(tκ) / κ) K` for the constant Dirac coefficient `K`. -/
theorem diracFundamentalMatrix_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ c) t z =
      cosh (t * κ) • 1 + (sinh (t * κ) / κ) • diracCoeff (fun _ ↦ c) z 0 := by
  have hP : (fun s ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff (fun _ ↦ c) z s)) =
      fun _ ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff (fun _ ↦ c) z 0) :=
    funext fun s ↦ by rw [diracCoeff_const_apply]
  have hKK : toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff (fun _ ↦ c) z 0) *
      toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff (fun _ ↦ c) z 0) = κ ^ 2 • 1 := by
    rw [← map_mul, diracCoeff_const_mul_self, hκ2, map_smul, map_one]
  apply EquivLike.injective (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  rw [toEuclideanCLM_diracFundamentalMatrix, hP,
    propagator_const_eq_cosh_add_sinh_of_sq_eq hκ hKK, sub_zero]
  simp only [map_add, map_smul, map_one]

/-- **The fundamental matrix of a constant potential at `z² = |c|²`.** Then the Dirac coefficient
`K` squares to zero and `M_c(t, z) = 1 + t K`. -/
theorem diracFundamentalMatrix_const_of_sq_eq (c z : ℂ) (hz : z ^ 2 = (‖c‖ : ℂ) ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ c) t z = 1 + (t : ℂ) • diracCoeff (fun _ ↦ c) z 0 := by
  have hP : (fun s ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff (fun _ ↦ c) z s)) =
      fun _ ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff (fun _ ↦ c) z 0) :=
    funext fun s ↦ by rw [diracCoeff_const_apply]
  have hKK : toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff (fun _ ↦ c) z 0) *
      toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff (fun _ ↦ c) z 0) = 0 := by
    rw [← map_mul, diracCoeff_const_mul_self, hz, sub_self, zero_smul, map_zero]
  apply EquivLike.injective (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  rw [toEuclideanCLM_diracFundamentalMatrix, hP, propagator_const_eq_one_add_of_sq_eq_zero hKK,
    sub_zero]
  simp only [map_add, map_smul, map_one]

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

end TauCeti
