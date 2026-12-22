/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Entropy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Cayley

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

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Real

namespace TauCeti.Examples.CayleyEntropy

/-- For `μ = dx` and `β = 0` the measure on the circle is normalised arc length itself, and the
divergence is `0`. -/
theorem klDiv_volume :
    klDiv normalizedCircleArcLength ((volume : Measure ℝ).cayleyCircleMeasure 0) = 0 := by
  rw [Measure.cayleyCircleMeasure_def, zero_smul, add_zero,
    ← cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, map_boundaryCayley_cauchyMeasure, klDiv_self]

/-- For `μ = 2 dx` and `β = 0` the divergence is `1 - log 2`. The mass correction `ν(X) - 1 = 1` is
needed: without it the value would be negative. -/
theorem klDiv_two_smul_volume :
    klDiv normalizedCircleArcLength (((2 : ℝ≥0∞) • volume : Measure ℝ).cayleyCircleMeasure 0) =
      ENNReal.ofReal (1 - Real.log 2) := by
  have hμ : IsPoissonFinite ((2 : ℝ≥0∞) • volume) :=
    isPoissonFinite_volume.smul_measure ENNReal.ofNat_ne_top
  have hw : ((2 : ℝ≥0∞) • volume : Measure ℝ).rnDeriv volume =ᵐ[volume] fun _ ↦ 2 := by
    filter_upwards [Measure.rnDeriv_smul_left_of_ne_top' (volume : Measure ℝ) volume
      (r := 2) ENNReal.ofNat_ne_top, Measure.rnDeriv_self (volume : Measure ℝ)] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]
  have hlog : (fun x ↦ Real.log (((2 : ℝ≥0∞) • volume : Measure ℝ).rnDeriv volume x).toReal)
      =ᵐ[upperHalfPlanePoissonMeasure] fun _ ↦ Real.log 2 :=
    upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le (hw.mono fun x hx ↦ by simp [hx])
  rw [klDiv_normalizedCircleArcLength_cayleyCircleMeasure hμ ENNReal.zero_ne_top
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
    klDiv normalizedCircleArcLength ((0 : Measure ℝ).cayleyCircleMeasure 1) = ∞ := by
  refine (klDiv_normalizedCircleArcLength_cayleyCircleMeasure_eq_top_iff
    (isPoissonFinite_of_isFiniteMeasure 0) ENNReal.one_ne_top).2 fun h ↦ ?_
  obtain ⟨x, h1, h2⟩ := (h.1.and (Measure.rnDeriv_zero (volume : Measure ℝ))).exists
  simp [h2] at h1

/-- For `μ = 1_{ℝ ∖ [0, 1]} dx` the divergence is infinite, although `Real.log` of the density
vanishes everywhere because of the convention `Real.log 0 = 0`: positivity of the density is a
separate condition. -/
theorem klDiv_restrict_compl_Icc :
    klDiv normalizedCircleArcLength ((volume.restrict (Icc (0 : ℝ) 1)ᶜ).cayleyCircleMeasure 0) =
      ∞ := by
  refine (klDiv_normalizedCircleArcLength_cayleyCircleMeasure_eq_top_iff
    (isPoissonFinite_volume.mono Measure.restrict_le_self) ENNReal.zero_ne_top).2 fun h ↦ ?_
  have h0 : ∀ᵐ x : ℝ, x ∉ Icc (0 : ℝ) 1 := by
    filter_upwards [h.1, Measure.rnDeriv_restrict_self (volume : Measure ℝ)
      measurableSet_Icc.compl] with x h1 h2 hx
    rw [h2, indicator_of_notMem (notMem_compl_iff.2 hx)] at h1
    simp at h1
  simpa using measure_eq_zero_iff_ae_notMem.2 h0

end TauCeti.Examples.CayleyEntropy
