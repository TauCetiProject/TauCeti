/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The regularized modular multiplier

Multiplication by `z * (1 - z)` makes the oscillating modular phase jointly continuous
in time and the spectral variable, including at zero and one. This allows continuous
functional calculus on the range of the regularizer.

See Rieffel and van Daele, *A bounded operator approach to Tomita–Takesaki theory*, §3.
Adapted from Bora Basa’s `OperatorTheory.SpectralTheory.RegularizedMultiplier`.
-/

namespace TauCeti.Modular

/-- The modular phase regularized by the polynomial `z * (1 - z)`. -/
public noncomputable def regularizedMultiplier (t : ℝ) (z : ℂ) : ℂ :=
  z * (1 - z) * Complex.exp (((t * Real.log ‖(1 - z) / z‖ : ℝ) : ℂ) * Complex.I)

/-- Evaluate the regularized multiplier at a complex spectral parameter. -/
public theorem regularizedMultiplier_apply (t : ℝ) (z : ℂ) :
    regularizedMultiplier t z =
      z * (1 - z) * Complex.exp (((t * Real.log ‖(1 - z) / z‖ : ℝ) : ℂ) * Complex.I) :=
  (rfl)

@[simp] public theorem regularizedMultiplier_zero (z : ℂ) :
    regularizedMultiplier 0 z = z * (1 - z) := by simp [regularizedMultiplier]

@[simp] public theorem regularizedMultiplier_apply_zero (t : ℝ) :
    regularizedMultiplier t 0 = 0 := by simp [regularizedMultiplier]

@[simp] public theorem regularizedMultiplier_apply_one (t : ℝ) :
    regularizedMultiplier t 1 = 0 := by simp [regularizedMultiplier]

/-- The time evolution preserves the absolute value of the regularizer. -/
@[simp] public theorem norm_regularizedMultiplier (t : ℝ) (z : ℂ) :
    ‖regularizedMultiplier t z‖ = ‖z * (1 - z)‖ := by
  rw [regularizedMultiplier_apply, norm_mul, Complex.norm_exp]
  simp

/-- Joint continuity in real time and the spectral parameter, including zero and one. -/
public theorem continuous_regularizedMultiplier :
    Continuous (fun p : ℝ × ℂ => regularizedMultiplier p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  by_cases hz : z * (1 - z) = 0
  · have h : regularizedMultiplier t z = 0 := by simp [regularizedMultiplier, hz]
    rw [ContinuousAt, h, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_regularizedMultiplier]
    have hc : Continuous (fun p : ℝ × ℂ => ‖p.2 * (1 - p.2)‖) := by fun_prop
    simpa only [hz, norm_zero] using hc.tendsto (t, z)
  · obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hz
    have c := norm_ne_zero_iff.mpr (div_ne_zero b a)
    unfold regularizedMultiplier
    fun_prop (disch := first | exact a | exact b | exact c)

open scoped ComplexConjugate in
/-- Reflection about the midpoint followed by conjugation preserves the regularized
multiplier up to conjugation, including at the endpoints. -/
public theorem conj_regularizedMultiplier_one_sub (t : ℝ) (z : ℂ) :
    conj (regularizedMultiplier t (conj (1 - z))) = regularizedMultiplier t z := by
  have hz : 1 - conj (1 - z) = conj z := by simp
  have hlog : Real.log ‖(1 - conj (1 - z)) / conj (1 - z)‖ =
      -Real.log ‖(1 - z) / z‖ := by
    rw [hz, ← map_div₀, Complex.norm_conj, ← inv_div, norm_inv, Real.log_inv]
  rw [regularizedMultiplier_apply, hlog, regularizedMultiplier_apply]
  simp [← Complex.exp_conj, mul_comm (1 - z)]

end TauCeti.Modular
