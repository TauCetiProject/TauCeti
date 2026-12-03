/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.NumberTheory.LocalField.Haar.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.NormedField

/-!
# Gauge measures in coordinates

`TauCeti.GaugeMeasure.chartMeasure` weights the product of the normalized additive Haar
measures `TauCeti.localAddHaar` by a root of the normalized absolute value
`TauCeti.normalizedAbsoluteValue` of a chart coefficient.
`TauCeti.GaugeMeasure.chartMeasure_eq_withDensity` gives its density presentation.
`TauCeti.GaugeMeasure.chartMeasure_apply` evaluates the measure by a set integral, and
`TauCeti.GaugeMeasure.lintegral_chartMeasure` computes integrals against it.

## References

The root-density convention follows Groechenig–Wyss–Ziegler,
*Geometric stabilisation via p-adic integration*
(arXiv:1810.06739, §2.1, p. 5 and Proposition 2.1, p. 6) and *Mirror symmetry for moduli spaces
of Higgs bundles via p-adic integration* (arXiv:1707.06417v3, §4.1).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti.GaugeMeasure

variable {ι K : Type*} [Fintype ι] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The measure of a chart coefficient `f` of an `r`-fold top form over the
nonarchimedean local field `K`, in a chart with finitely many coordinates, where `r`
is positive.
Its density is the `r`-th root of `normalizedAbsoluteValue K (f x)` against the product
of `localAddHaar K` in the coordinates, following Groechenig–Wyss–Ziegler
(see the module references). -/
noncomputable def chartMeasure (r : ℕ+) (f : (ι → K) → K) : Measure (ι → K) :=
  (Measure.pi fun _ : ι ↦ localAddHaar K).withDensity fun x ↦
    ((normalizedAbsoluteValue K (f x) : ℝ≥0) : ℝ≥0∞) ^ (1 / (r : ℝ))

/-- The definition of `chartMeasure` as the product Haar measure with its gauge density. -/
@[simp]
theorem chartMeasure_eq_withDensity (r : ℕ+) (f : (ι → K) → K) :
    chartMeasure r f = (Measure.pi fun _ : ι ↦ localAddHaar K).withDensity
      (fun x ↦ ((normalizedAbsoluteValue K (f x) : ℝ≥0) : ℝ≥0∞) ^ (1 / (r : ℝ))) := by
  rw [chartMeasure]

/-- If the chart coefficient `f` is almost everywhere measurable for the coordinate Haar
product, integrating any `g` against `chartMeasure` multiplies it by the gauge density. -/
theorem lintegral_chartMeasure (r : ℕ+) (f : (ι → K) → K) (g : (ι → K) → ℝ≥0∞)
    (hf : AEMeasurable f (Measure.pi fun _ : ι ↦ localAddHaar K)) :
    ∫⁻ x, g x ∂chartMeasure r f =
      ∫⁻ x, ((normalizedAbsoluteValue K (f x) : ℝ≥0) : ℝ≥0∞) ^ (1 / (r : ℝ)) * g x
        ∂(Measure.pi fun _ : ι ↦ localAddHaar K) := by
  rw [chartMeasure_eq_withDensity]
  refine lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    ((continuous_normalizedAbsoluteValue_rpow (1 / (r : ℝ))).measurable.comp_aemeasurable hf)
    (Filter.Eventually.of_forall fun x ↦ ?_) g
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top

/-- The measure of a set `s` is the integral over `s` of the gauge density.
The formula holds for all sets because the product of `localAddHaar K` is sigma-finite. -/
@[simp↓]
theorem chartMeasure_apply (r : ℕ+) (f : (ι → K) → K) (s : Set (ι → K)) :
    chartMeasure r f s =
      ∫⁻ x in s, ((normalizedAbsoluteValue K (f x) : ℝ≥0) : ℝ≥0∞) ^ (1 / (r : ℝ))
        ∂(Measure.pi fun _ : ι ↦ localAddHaar K) := by
  exact withDensity_apply' _ s

end TauCeti.GaugeMeasure
