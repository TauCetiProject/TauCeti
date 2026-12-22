/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Entropy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Checks for the entropy of arc length relative to a measure on the real line

For a Poisson-finite measure `μ` on the real line and `β ≥ 0`, let `ν` be the measure
`C_*(dμ / (π (1 + x²))) + β δ₁` on the circle and `σ` normalised arc length.

* `μ = dx`, `β = 0`: `ν = σ` and the divergence is `0` (`klDiv_volume`).
* `μ = 2 dx`, `β = 0`: the divergence is `1 - log 2` (`klDiv_two_smul_volume`).
* `μ = 0`, `β = 1`: the divergence is infinite (`klDiv_zero_add_dirac`).
* `μ = dx` off `[0, 1]`, `β = 0`: the divergence is infinite (`klDiv_restrict_compl_Icc`).
-/

public section

open InformationTheory MeasureTheory Set
open scoped ENNReal Real

namespace TauCeti.Examples.CayleyEntropy

/-- For `μ = dx` and `β = 0` the measure on the circle is normalised arc length itself, and the
divergence is `0`. -/
theorem klDiv_volume :
    klDiv (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength)
      ((volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
        (0 : ℝ≥0∞) • Measure.dirac 1) = 0 := by
  have : IsFiniteMeasure (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [zero_smul, add_zero, map_boundaryCayley_withDensity_volume, klDiv_self]

/-- For `μ = 2 dx` and `β = 0` the divergence is `1 - log 2`. The mass correction `ν(X) - 1 = 1` is
needed: without it the value would be negative. -/
theorem klDiv_two_smul_volume :
    klDiv (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength)
      ((((2 : ℝ≥0∞) • volume).withDensity fun x : ℝ ↦
        ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley + (0 : ℝ≥0∞) • Measure.dirac 1) =
      ENNReal.ofReal (1 - Real.log 2) := by
  have hμ : IsPoissonFinite ((2 : ℝ≥0∞) • volume) := by
    rw [isPoissonFinite_iff]
    exact ((isPoissonFinite_iff _).1 isPoissonFinite_volume).smul_measure ENNReal.ofNat_ne_top
  have hw : ((2 : ℝ≥0∞) • volume : Measure ℝ).rnDeriv volume =ᵐ[volume] fun _ ↦ 2 := by
    filter_upwards [Measure.rnDeriv_smul_left_of_ne_top' (volume : Measure ℝ) volume
      (r := 2) ENNReal.ofNat_ne_top, Measure.rnDeriv_self (volume : Measure ℝ)] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]
  have hP : upperHalfPlanePoissonMeasure ≪ volume := by
    rw [upperHalfPlanePoissonMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hlog : (fun x ↦ Real.log (((2 : ℝ≥0∞) • volume : Measure ℝ).rnDeriv volume x).toReal)
      =ᵐ[upperHalfPlanePoissonMeasure] fun _ ↦ Real.log 2 :=
    hP.ae_le (hw.mono fun x hx ↦ by simp [hx])
  have : IsFiniteMeasure upperHalfPlanePoissonMeasure :=
    ⟨by rw [upperHalfPlanePoissonMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
  rw [klDiv_circleArcLength_map_boundaryCayley hμ ENNReal.zero_ne_top
    (hw.mono fun x hx ↦ by simp [hx]) ((integrable_const
      (μ := upperHalfPlanePoissonMeasure) (Real.log 2)).congr hlog.symm),
    integral_congr_ae hlog, integral_const, integral_smul_measure, integral_univ_inv_one_add_sq,
    measureReal_def, upperHalfPlanePoissonMeasure_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
  congr 1
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_zero, smul_eq_mul]
  field_simp
  ring

/-- For `μ = 0` and `β = 1` the measure on the circle is the point mass at `1`, and the divergence
is infinite. -/
theorem klDiv_zero_add_dirac :
    klDiv (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength)
      (((0 : Measure ℝ).withDensity fun x : ℝ ↦
        ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
          (1 : ℝ≥0∞) • Measure.dirac 1) = ∞ := by
  refine (klDiv_circleArcLength_map_boundaryCayley_eq_top_iff ((isPoissonFinite_iff _).2
    integrable_zero_measure) ENNReal.one_ne_top).2 fun h ↦ ?_
  obtain ⟨x, h1, h2⟩ := (h.1.and (Measure.rnDeriv_zero (volume : Measure ℝ))).exists
  simp [h2] at h1

/-- For `μ = 1_{ℝ ∖ [0, 1]} dx` the divergence is infinite, although `Real.log` of the density
vanishes everywhere because of the convention `Real.log 0 = 0`: positivity of the density is a
separate condition. -/
theorem klDiv_restrict_compl_Icc :
    klDiv (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength)
      (((volume.restrict (Icc (0 : ℝ) 1)ᶜ).withDensity fun x : ℝ ↦
        ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
          (0 : ℝ≥0∞) • Measure.dirac 1) = ∞ := by
  refine (klDiv_circleArcLength_map_boundaryCayley_eq_top_iff ((isPoissonFinite_iff _).2
    (((isPoissonFinite_iff _).1 isPoissonFinite_volume).mono_measure Measure.restrict_le_self))
    ENNReal.zero_ne_top).2 fun h ↦ ?_
  have h0 : ∀ᵐ x : ℝ, x ∉ Icc (0 : ℝ) 1 := by
    filter_upwards [h.1, Measure.rnDeriv_restrict_self (volume : Measure ℝ)
      measurableSet_Icc.compl] with x h1 h2 hx
    rw [h2, indicator_of_notMem (notMem_compl_iff.2 hx)] at h1
    simp at h1
  simpa using measure_eq_zero_iff_ae_notMem.2 h0

end TauCeti.Examples.CayleyEntropy
