/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov

/-!
# Coupling bounds for glued Lévy–Prokhorov edistance

A coupling with small mass on pairs of large cross distance bounds the Lévy–Prokhorov edistance
between the two measures embedded in the glued space. This is the form of
`TauCeti.gromovProkhorovEDist_le_of_isCoupling` for one fixed metric coupling `f`, before the
infimum over metric couplings.

## Main results

* `TauCeti.levyProkhorovEDist_map_inl_inr_le_of_isCoupling`: the bound for one fixed metric
  coupling.

## References

* V. Strassen, *The existence of probability measures with given marginals*, Ann. Math. Statist.
  36 (1965), 423–439; the bound is the easy half of the comparison of Prokhorov distance with
  couplings.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

universe u v

namespace TauCeti

/-- If a coupling `π` of `μ` and `ν` gives mass at most `δ` to the pairs at cross distance at
least `δ`, then in the space glued by that cross distance the pushed measures have
Lévy–Prokhorov edistance at most `δ`. This is the form of
`gromovProkhorovEDist_le_of_isCoupling` for one fixed metric coupling `f`, before the infimum over
metric couplings. -/
theorem levyProkhorovEDist_map_inl_inr_le_of_isCoupling
    {X : Type u} {Y : Type v} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {f : X → Y → ℝ≥0∞} {δ : ℝ≥0∞} (hf : IsMetricCoupling f) {π : Measure (X × Y)}
    (hπ : IsCoupling π μ ν) (h : π {z | δ ≤ f z.1 z.2} ≤ δ) :
    letI := hf.pseudoEMetricSpace
    levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) ≤ δ :=
  levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling hf
    (fun _ ↦ hπ.measure_le_of_measure_setOf_le h)
    (fun _ ↦ hπ.measure_le_of_measure_setOf_le_right h)

end TauCeti
