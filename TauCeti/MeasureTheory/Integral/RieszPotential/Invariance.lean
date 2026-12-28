/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Energy
public import TauCeti.MeasureTheory.Integral.RieszPotential.Kelvin

/-!
# Kelvin invariance of Riesz energy

If neither measure charges the common centre, simultaneous Kelvin transformation preserves
their mutual Riesz energy (`TauCeti.rieszMutualEnergy_rieszKelvin`). In particular, the Kelvin
transform preserves the energy of any measure that does not charge the centre
(`TauCeti.energy_rieszKelvin`), so it preserves the class of such measures with finite energy.

The weight in the outer integral cancels the factor from the transformation of potentials.
This works for extended nonnegative integrals, including infinite energies.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter IV, §5,
  formulas (4.5.2)–(4.5.4), p. 261.
-/

public section

namespace TauCeti

open MeasureTheory EuclideanGeometry
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {α : ℝ} {x₀ : E} {μ ν : Measure E}

/-- The mutual Riesz energy of two measures is invariant under simultaneous Kelvin
transformation about a centre charged by neither measure. -/
@[simp]
theorem rieszMutualEnergy_rieszKelvin (hμ : μ {x₀} = 0) (hν : ν {x₀} = 0) :
    rieszMutualEnergy α (Real.rieszKelvin α x₀ μ) (Real.rieszKelvin α x₀ ν) =
      rieszMutualEnergy α μ ν := by
  have hae : ∀ᵐ x ∂μ, x ≠ x₀ := by simpa [ae_iff] using hμ
  have hfin : ∀ᵐ x ∂μ, ‖x - x₀‖ₑ ^ (α - Module.finrank ℝ E) < ∞ :=
    hae.mono fun x hx ↦ (ENNReal.rpow_ne_top_of_ne_zero
      (by simp [eNorm_eq_zero, sub_eq_zero, hx]) eNorm_ne_top).lt_top
  -- Inversion is a measurable equivalence, so the outer change of variables does not
  -- require measurability of the potential or s-finiteness of the inner measure.
  have hi : MeasurableEmbedding (inversion x₀ 1) :=
    (MeasurableEquiv.ofInvolutive _ (inversion_involutive x₀ one_ne_zero)
      (measurable_inversion x₀ 1)).measurableEmbedding
  simp only [rieszMutualEnergy_def, Real.rieszKelvin_def α x₀ μ]
  rw [hi.lintegral_map, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop) hfin]
  refine lintegral_congr_ae (hae.mono fun x hx ↦ ?_)
  have hpot := Real.rieszPotential_rieszKelvin α hν hx
  simp only [rieszPotential_def, eNorm_one, mul_one] at hpot
  have hx₀ : ‖x - x₀‖ₑ ≠ 0 := by simp [eNorm_eq_zero, sub_eq_zero, hx]
  have hcancel : ‖x - x₀‖ₑ ^ (α - Module.finrank ℝ E) *
      ‖x - x₀‖ₑ ^ ((Module.finrank ℝ E : ℝ) - α) = 1 := by
    rw [← ENNReal.rpow_add _ _ hx₀ eNorm_ne_top, sub_add_sub_cancel]
    simp
  rw [Pi.mul_apply, hpot, ← mul_assoc, hcancel, one_mul]

/-- The Kelvin transform of order `α` preserves the `(n - α)`-energy of a measure
that does not charge the centre. -/
@[simp]
theorem energy_rieszKelvin (hμ : μ {x₀} = 0) :
    energy ((Module.finrank ℝ E : ℝ) - α) (Real.rieszKelvin α x₀ μ) =
      energy ((Module.finrank ℝ E : ℝ) - α) μ := by
  simpa only [rieszMutualEnergy_self] using rieszMutualEnergy_rieszKelvin (α := α) hμ hμ

end TauCeti
