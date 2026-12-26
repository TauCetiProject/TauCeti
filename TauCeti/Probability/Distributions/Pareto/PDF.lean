/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Pareto
/-!
# Density API for the Pareto distribution

This file connects the Pareto law to `HasPDF`, `pdf`, and the Radon--Nikodym derivative, allowing
consumers to pass between distributional and density formulations.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace TauCeti.Probability
/-- The `ℝ≥0∞`-valued Pareto density is measurable. -/
theorem measurable_paretoPDF (t r : ℝ) : Measurable (paretoPDF t r) := by
  unfold paretoPDF
  exact (measurable_paretoPDFReal t r).ennreal_ofReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
/-- A variable with a Pareto law has a density. -/
theorem hasPDF_of_hasLaw_paretoMeasure {t r : ℝ} (hX : HasLaw X (paretoMeasure t r) P) :
    HasPDF X P :=
  HasLaw.hasPDF (by simpa only [paretoMeasure] using hX)
    (measurable_paretoPDF t r).aemeasurable
/-- The density of a Pareto law is `paretoPDF`. -/
theorem pdf_eq_paretoPDF_of_hasLaw_paretoMeasure {t r : ℝ}
    (hX : HasLaw X (paretoMeasure t r) P) : pdf X P =ᵐ[volume] paretoPDF t r :=
  HasLaw.pdf_eq (by simpa only [paretoMeasure] using hX)
    (measurable_paretoPDF t r).aemeasurable
/-- The Radon--Nikodym derivative of a Pareto law is `paretoPDF`. -/
theorem rnDeriv_paretoMeasure (t r : ℝ) :
    (paretoMeasure t r).rnDeriv volume =ᵐ[volume] paretoPDF t r := by
  unfold paretoMeasure
  exact Measure.rnDeriv_withDensity volume (measurable_paretoPDF t r)
/-- A nonnegative multiple of a Pareto law is Lebesgue measure on `[t, ∞)` weighted by the same
multiple of the Pareto density. -/
theorem smul_paretoMeasure {c : ℝ} (hc : 0 ≤ c) (t r : ℝ) :
    ENNReal.ofReal c • paretoMeasure t r =
      (volume.restrict (Ici t)).withDensity fun x ↦
        ENNReal.ofReal (c * (r * t ^ r) * x ^ (-(r + 1))) := by
  rw [paretoMeasure, ← withDensity_smul _ (measurable_paretoPDF t r),
    ← withDensity_indicator measurableSet_Ici]
  congr 1 with x
  by_cases hx : t ≤ x
  · rw [indicator_of_mem (mem_Ici.2 hx), Pi.smul_apply, paretoPDF_of_le hx, smul_eq_mul,
      ← ENNReal.ofReal_mul hc, mul_assoc c]
  · rw [indicator_of_notMem (by simpa using hx), Pi.smul_apply, paretoPDF_of_lt (not_le.1 hx),
      smul_zero]

end TauCeti.Probability
