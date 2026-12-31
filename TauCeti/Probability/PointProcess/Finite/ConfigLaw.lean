/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
import TauCeti.MeasureTheory.Integral.Lebesgue.MeasurableMinorant

/-!
# Normalised laws of finite configurations

`TauCeti.configLaw μ W h` is the measure with density `h / Z` against the Poisson reference
law of the window `W`, where `Z = ∫ h`. It is a probability measure when `0 < Z < ∞`,
and is zero when `Z = ∞`, or when `Z = 0` and `h` is a.e. measurable.

## Main statements

* `TauCeti.configLaw_apply`: evaluation on null-measurable events.
* `TauCeti.lintegral_configLaw`: integration for an a.e. measurable density.
* `TauCeti.isProbabilityMeasure_configLaw`: normalisation when `0 < Z < ∞`.
* `TauCeti.ae_ne_zero_configLaw`: `h` is almost everywhere nonzero under its normalised law.
* `TauCeti.exists_measurable_le_configLaw_eq`: if `h` is a.e. measurable for its own normalised law,
  then a measurable minorant of `h` has the same normalised law.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 6.1 (after Definition 6.2).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {W : Set S} {h : Finset S → ℝ≥0}

/-- The measure on finite configurations with unnormalised density `h` against the Poisson law
of the window `W` with intensity `μ`: its density is `h / Z`, where `Z = ∫ h` is the
normalising constant. It is a probability measure when `0 < Z < ∞`
(`TauCeti.isProbabilityMeasure_configLaw`) and the zero measure when `Z = ∞`, or when `Z = 0`
and `h` is a.e. measurable. -/
noncomputable def configLaw (μ : Measure S) (W : Set S) (h : Finset S → ℝ≥0) :
    Measure (Finset S) :=
  (poissonConfigLaw μ W).withDensity fun x => (h x : ℝ≥0∞) / ∫⁻ y, h y ∂poissonConfigLaw μ W

/-- The defining formula of `TauCeti.configLaw`. -/
theorem configLaw_def (μ : Measure S) (W : Set S) (h : Finset S → ℝ≥0) :
    configLaw μ W h = (poissonConfigLaw μ W).withDensity
      fun x => (h x : ℝ≥0∞) / ∫⁻ y, h y ∂poissonConfigLaw μ W :=
  (rfl)

/-- The mass that `configLaw μ W h` gives a null-measurable set `s` is the integral of `h` over `s`
divided by the normalising constant, when that constant is not `0`. -/
theorem configLaw_apply (hZ : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W ≠ 0) {s : Set (Finset S)}
    (hs : NullMeasurableSet s (poissonConfigLaw μ W)) :
    configLaw μ W h s =
      (∫⁻ x in s, h x ∂poissonConfigLaw μ W) / ∫⁻ x, h x ∂poissonConfigLaw μ W := by
  simp only [configLaw_def, withDensity_apply₀ _ hs, div_eq_mul_inv]
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ)

/-- An a.e. measurable density with zero lower integral gives the zero measure. -/
@[simp] theorem configLaw_eq_zero_of_lintegral_eq_zero
    (hh : AEMeasurable h (poissonConfigLaw μ W))
    (hZ : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W = 0) : configLaw μ W h = 0 := by
  rw [configLaw_def, ← withDensity_zero (μ := poissonConfigLaw μ W)]
  apply withDensity_congr_ae
  filter_upwards [(lintegral_eq_zero_iff' hh.coe_nnreal_ennreal).mp hZ] with x hx
  simp [hx]

/-- A density with infinite lower integral gives the zero measure. -/
@[simp] theorem configLaw_eq_zero_of_lintegral_eq_top
    (hZ : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W = ∞) : configLaw μ W h = 0 := by
  simp [configLaw_def, hZ]

/-- For an a.e. measurable density, integration against the configuration law is integration
against the Poisson law with weight `h`, divided by the normalising constant.
No measurability of the integrand is needed. -/
theorem lintegral_configLaw (hh : AEMeasurable h (poissonConfigLaw μ W))
    (f : Finset S → ℝ≥0∞) :
    ∫⁻ x, f x ∂configLaw μ W h =
      (∫⁻ x, f x * h x ∂poissonConfigLaw μ W) / ∫⁻ x, h x ∂poissonConfigLaw μ W := by
  by_cases hZ : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W = 0
  · have hh0 := (lintegral_eq_zero_iff' hh.coe_nnreal_ennreal).mp hZ
    have hprod : (fun x => f x * (h x : ℝ≥0∞)) =ᵐ[poissonConfigLaw μ W] 0 :=
      hh0.mono fun x hx => by simp [hx]
    rw [configLaw_eq_zero_of_lintegral_eq_zero hh hZ, lintegral_congr_ae hprod]
    simp
  rw [configLaw_def,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
      (hh.coe_nnreal_ennreal.div_const _) (ae_of_all _ fun x =>
        ENNReal.div_lt_top ENNReal.coe_ne_top hZ)]
  simpa only [Pi.mul_apply, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    lintegral_mul_const' _ (fun x => f x * h x) (ENNReal.inv_ne_top.mpr hZ)

/-- The zero density gives the zero measure. -/
@[simp] theorem configLaw_zero (μ : Measure S) (W : Set S) : configLaw μ W 0 = 0 := by
  exact configLaw_eq_zero_of_lintegral_eq_zero aemeasurable_const (by simp)

/-- If the normalising constant `∫ h` is neither `0` nor `∞`, then `configLaw μ W h` is a
probability measure. No measurability of `h` is needed. -/
theorem isProbabilityMeasure_configLaw (hZ : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W ≠ 0)
    (hZ' : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W ≠ ∞) :
    IsProbabilityMeasure (configLaw μ W h) :=
  ⟨by rw [configLaw_apply hZ MeasurableSet.univ.nullMeasurableSet, Measure.restrict_univ,
    ENNReal.div_self hZ hZ']⟩

/-- A function `h`, measurable or not, is almost everywhere nonzero under its normalised law. -/
theorem ae_ne_zero_configLaw (μ : Measure S) (W : Set S) (h : Finset S → ℝ≥0) :
    ∀ᵐ x ∂configLaw μ W h, h x ≠ 0 := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW]
  have := isProbabilityMeasure_poissonConfigLaw μ hW
  rw [configLaw_def]
  exact (ae_withDensity_ne_zero _ _).mono fun x hx h0 ↦ hx (by simp [h0])

/-- If `h` is a.e. measurable for its normalised law, which is weaker than for the Poisson
reference law when `h` has zeros, then there is a measurable `g ≤ h` with the same normalised
law. -/
theorem exists_measurable_le_configLaw_eq (hh : AEMeasurable h (configLaw μ W h)) :
    ∃ g : Finset S → ℝ≥0, Measurable g ∧ g ≤ h ∧ configLaw μ W h = configLaw μ W g := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · exact ⟨0, measurable_zero, zero_le, by
      simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW]⟩
  have := isProbabilityMeasure_poissonConfigLaw μ hW
  obtain ⟨g, hg, hgh, hgG, hgs⟩ :=
    hh.coe_nnreal_ennreal.exists_measurable_le_ae_eq_forall_setLIntegral_eq (poissonConfigLaw μ W)
  lift g to Finset S → ℝ≥0 using fun x ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hgh x)
  have hg' : Measurable g := measurable_coe_nnreal_ennreal_iff.1 hg
  refine ⟨g, hg', fun x ↦ ENNReal.coe_le_coe.1 (hgh x), ?_⟩
  have hZ : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W =
      ∫⁻ x, (g x : ℝ≥0∞) ∂poissonConfigLaw μ W := by
    simpa using hgs Set.univ
  by_cases hZ0 : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W = 0
  · -- `g` vanishes almost everywhere, but `h` does not vanish for the normalised law
    rw [configLaw_eq_zero_of_lintegral_eq_zero hg'.aemeasurable (hZ ▸ hZ0)]
    have hac : configLaw μ W h ≪ poissonConfigLaw μ W := withDensity_absolutelyContinuous _ _
    have hg0 := hac.ae_le ((lintegral_eq_zero_iff hg).1 (hZ ▸ hZ0))
    rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [ae_ne_zero_configLaw μ W h, hg0, hgG] with x hx h0 hgx
    exact hx (ENNReal.coe_eq_zero.1 (hgx.symm.trans h0))
  · ext s hs
    simp_rw [configLaw_def, withDensity_apply _ hs, div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hZ0), hgs, hZ,
      lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (hZ ▸ hZ0))]

end TauCeti
