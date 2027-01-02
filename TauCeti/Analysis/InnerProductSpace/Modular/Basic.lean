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

/-- Reflecting the spectral parameter about `1 / 2` reverses time. -/
@[simp] public theorem regularizedMultiplier_one_sub (t : ℝ) (z : ℂ) :
    regularizedMultiplier t (1 - z) = regularizedMultiplier (-t) z := by
  rw [regularizedMultiplier_apply, regularizedMultiplier_apply, sub_sub_cancel, ← inv_div,
    norm_inv, Real.log_inv]
  push_cast
  ring_nf

/-- Complex conjugation of the regularized multiplier reverses time and conjugates the
spectral parameter. -/
@[simp] public theorem star_regularizedMultiplier (t : ℝ) (z : ℂ) :
    star (regularizedMultiplier t z) = regularizedMultiplier (-t) (star z) := by
  have hn : ‖(1 - star z) / star z‖ = ‖(1 - z) / z‖ := by
    rw [← Complex.norm_conj, map_div₀, map_sub, map_one, Complex.star_def, Complex.conj_conj]
  rw [regularizedMultiplier_apply, regularizedMultiplier_apply, hn, star_mul', star_mul',
    star_sub, star_one, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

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

end TauCeti.Modular
