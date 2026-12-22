/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance
public import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling

/-!
# The correspondence bound for the Gromov–Hausdorff–Prokhorov distance

A correspondence `C` of distortion at most `2 * η`, together with a coupling of two measures that
gives mass at most `ε` to `Cᶜ`, bounds the cost of the explicit bounded-infimum metric coupling by
`η + max η ε`, and hence bounds the Gromov–Hausdorff–Prokhorov distance by the same quantity. The
Hausdorff term is at most `η`, and the glued Lévy–Prokhorov term is at most `max η ε`. Neither
closedness nor measurability of `C` is needed: all exceptional sets are evaluated by the outer
measure.

## Main results

* `TauCeti.ghpCost_le_of_isCorrespondence`: the correspondence bound for one explicit metric
  coupling.
* `TauCeti.ghpEDist_le_of_isCorrespondence`: the corresponding bound on the distance.

## References

* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781; read in arXiv:0712.3688v2, Proposition 6, (23), and its proof, pp. 39–40.
  Miermont uses the maximum convention and a compact correspondence; here the cost is a sum and the
  correspondence need be neither closed nor measurable.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

universe u v

namespace TauCeti

/-- A correspondence of distortion at most `2 * η` and a coupling of the measures giving mass at
most `ε` to its complement bound the cost of the explicit bounded-infimum metric coupling by
`η + max η ε`. -/
theorem ghpCost_le_of_isCorrespondence {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {C : Set (X × Y)} (hC : IsCorrespondence C)
    {η ε : ℝ≥0∞} (hη : distortion C ≤ 2 * η) {π : Measure (X × Y)}
    (hπ : IsCoupling π μ ν) (hε : π Cᶜ ≤ ε) :
    ghpCost (isMetricCoupling_biInf_of_distortion_le hη) μ ν ≤ η + max η ε := by
  rw [ghpCost_def]
  refine add_le_add (hausdorffEDist_le_of_isCorrespondence hC hη) ?_
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦
    levyProkhorovEDist_map_inl_inr_le_of_isCoupling
      (isMetricCoupling_biInf_of_distortion_le hη) hπ ?_
  calc
    π {z | δ ≤ ⨅ (p : X × Y) (_ : p ∈ C), edist z.1 p.1 + η + edist p.2 z.2}
        ≤ π Cᶜ := measure_mono fun z hz hzC ↦ by
          rw [Set.mem_ofPred_eq, ENNReal.biInf_edist_add_add_edist_eq_of_mem η hzC] at hz
          exact (not_le_of_gt ((le_max_left η ε).trans_lt hδ)) hz
    _ ≤ ε := hε
    _ ≤ δ := (le_max_right η ε).trans hδ.le

/-- On pseudometric spaces with any σ-algebras, a correspondence `C` of distortion at most `2 * η`
and a coupling of the measures whose outer mass on `Cᶜ` is at most `ε` bound the
Gromov–Hausdorff–Prokhorov distance by `η + max η ε`. -/
theorem ghpEDist_le_of_isCorrespondence {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {C : Set (X × Y)} (hC : IsCorrespondence C)
    {η ε : ℝ≥0∞} (hη : distortion C ≤ 2 * η) {π : Measure (X × Y)}
    (hπ : IsCoupling π μ ν) (hε : π Cᶜ ≤ ε) :
    ghpEDist μ ν ≤ η + max η ε :=
  (ghpEDist_le_ghpCost (isMetricCoupling_biInf_of_distortion_le hη) μ ν).trans
    (ghpCost_le_of_isCorrespondence hC hη hπ hε)

end TauCeti
