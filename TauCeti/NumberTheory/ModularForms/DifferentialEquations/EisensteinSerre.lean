/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Second and third Serre derivatives of E₄ and its monic third-order equation.
-/

public noncomputable section
open scoped BigOperators
open UpperHalfPlane Derivative EisensteinSeries ModularForm

namespace TauCeti.ModularCovariantDifferentialEquations

/-- Ramanujan's identities give the second changing-weight jet of `E₄`. -/
theorem serreDerivative_serreDerivative_E₄ :
    serreDerivative 6 (serreDerivative 4 E₄) = (6⁻¹ : ℂ) • E₄ ^ 2 := by
  calc
    _ = serreDerivative 6 ((-3⁻¹ : ℂ) • (E₆ : ℍ → ℂ)) := by
      rw [Derivative.serreDerivative_E₄]
    _ = (-3⁻¹ : ℂ) • serreDerivative 6 (E₆ : ℍ → ℂ) :=
      Derivative.serreDerivative_smul 6 (-3⁻¹) E₆.holo'
    _ = _ := by
      rw [Derivative.serreDerivative_E₆]
      ext τ
      simp [Pi.smul_apply]
      ring

/-- Ramanujan's identities give the third changing-weight jet of `E₄`. -/
theorem serreDerivative_serreDerivative_serreDerivative_E₄ :
    serreDerivative 8 (serreDerivative 6 (serreDerivative 4 E₄)) =
      (-9⁻¹ : ℂ) • (E₄ * E₆) := by
  rw [serreDerivative_serreDerivative_E₄]
  calc
    serreDerivative 8 ((6⁻¹ : ℂ) • ((E₄ : ℍ → ℂ) ^ 2)) =
        (6⁻¹ : ℂ) • serreDerivative 8 ((E₄ : ℍ → ℂ) ^ 2) :=
      Derivative.serreDerivative_smul 8 6⁻¹ (E₄.holo'.pow 2)
    _ = (6⁻¹ : ℂ) •
        (serreDerivative 4 (E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ) +
          (E₄ : ℍ → ℂ) * serreDerivative 4 (E₄ : ℍ → ℂ)) := by
      congr 1
      rw [pow_two]
      have hm := Derivative.serreDerivative_mul 4 4 E₄.holo' E₄.holo'
      convert hm using 1
      norm_num
    _ = _ := by
      rw [Derivative.serreDerivative_E₄]
      ext τ
      simp [Pi.smul_apply]
      ring

/-- E₄ satisfies the monic third-order changing-weight Serre equation. -/
theorem serreDerivative_third_E₄_sub_eq_zero :
    serreDerivative 8 (serreDerivative 6 (serreDerivative 4 E₄)) -
      (3⁻¹ : ℂ) • ((E₄ : ℍ → ℂ) * serreDerivative 4 E₄) = 0 := by
  rw [serreDerivative_serreDerivative_serreDerivative_E₄, Derivative.serreDerivative_E₄]
  ext τ
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply, smul_eq_mul]
  ring

end TauCeti.ModularCovariantDifferentialEquations
