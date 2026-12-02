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

/-!
# Gauge measures in coordinates

`TauCeti.GaugeMeasure.chartMeasure` weights the product of the normalized additive Haar
measures `TauCeti.localAddHaar` by a root of the normalized absolute value
`TauCeti.normalizedAbsoluteValue` of a chart coefficient.
`TauCeti.GaugeMeasure.chartMeasure_apply` evaluates the measure by a set integral.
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
of `localAddHaar K` in the coordinates. -/
noncomputable def chartMeasure (r : ℕ+) (f : (ι → K) → K) : Measure (ι → K) :=
  (Measure.pi fun _ : ι ↦ localAddHaar K).withDensity fun x ↦
    ((normalizedAbsoluteValue K (f x) : ℝ≥0) : ℝ≥0∞) ^ (1 / (r : ℝ))

/-- The measure of a set `s` is the integral over `s` of the gauge density.
The formula holds for all sets because the product of `localAddHaar K` is sigma-finite. -/
@[simp]
theorem chartMeasure_apply (r : ℕ+) (f : (ι → K) → K) (s : Set (ι → K)) :
    chartMeasure r f s =
      ∫⁻ x in s, ((normalizedAbsoluteValue K (f x) : ℝ≥0) : ℝ≥0∞) ^ (1 / (r : ℝ))
        ∂(Measure.pi fun _ : ι ↦ localAddHaar K) := by
  exact withDensity_apply' _ s

end TauCeti.GaugeMeasure
