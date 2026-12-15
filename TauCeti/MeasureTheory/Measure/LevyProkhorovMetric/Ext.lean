/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Extensionality for the Lévy–Prokhorov edistance

Finite Borel measures at zero Lévy–Prokhorov edistance are equal.

## Main results

* `MeasureTheory.eq_of_levyProkhorovEDist_eq_zero`: finite Borel measures at zero Lévy–Prokhorov
  edistance are equal.

## Implementation notes

The proof adapts Mathlib's
`MeasureTheory.LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure` to finite measures:
closed sets generate the Borel σ-algebra, and zero Lévy–Prokhorov edistance gives equality on them.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- Finite Borel measures at zero Lévy–Prokhorov edistance are equal. -/
theorem eq_of_levyProkhorovEDist_eq_zero {Ω : Type*} [PseudoEMetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : levyProkhorovEDist μ ν = 0) : μ = ν := by
  have hclosed (F : Set Ω) (hF : IsClosed F) : μ F = ν F :=
    measure_eq_measure_of_levyProkhorovEDist_eq_zero_of_isClosed h hF
      ⟨1, zero_lt_one, measure_ne_top _ _⟩ ⟨1, zero_lt_one, measure_ne_top _ _⟩
  apply MeasureTheory.ext_of_generate_finite {s : Set Ω | IsClosed s} ?_
    isPiSystem_isClosed (fun s hs ↦ hclosed s hs) (hclosed univ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := Ω), borel_eq_generateFrom_isClosed]

end MeasureTheory
