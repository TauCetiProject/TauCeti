/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter
import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling.Distance
import TauCeti.Topology.UnitInterval.Distance

/-!
# Lower bounds for the Gromov–Hausdorff–Prokhorov distance

Forgetting the measures cannot increase distance: `TauCeti.ghDist_le_ghpDist` compares the
Gromov–Hausdorff distance of the whole carriers with the Gromov–Hausdorff–Prokhorov distance.
In particular the diameters differ by at most twice the latter distance. Neither bound needs
full support, nor even a relation between the two total masses.

Dropping the Hausdorff distance of the carriers cannot increase it either: by
`TauCeti.gromovProkhorovEDist_le_ghpEDist`, the Gromov–Prokhorov distance of the measures is at most
the Gromov–Hausdorff–Prokhorov distance, for arbitrary measures on extended pseudometric spaces.

The two terms together control the masses of balls about every point of the carrier:
`TauCeti.exists_measure_eball_le_of_ghpEDist_lt` bounds the mass of each ball of one space from
below by the mass of a slightly smaller ball of the other, up to a small error.

For a space carrying a single atom of mass one, `TauCeti.ghpEDist_dirac_dirac_of_subsingleton`
computes the distance to a point. It distinguishes the cost of matching the atom from the cost
of ignoring it and comparing just the carriers.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, arXiv:1202.5464v1, (15), p. 10. For the
  diameter estimate we use the factor two required by the Hausdorff distance convention here.
* S. Athreya, W. Löhr and A. Winter, *The gap between Gromov-vague and Gromov–Hausdorff-vague
  topology*, Stochastic Process. Appl. 126 (2016), 2527–2553; read in arXiv:1407.6309v2,
  proof of Proposition 5.5, p. 19, for comparing the balls of two close spaces.
* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/GHPUnderlyingGH.lean`,
  `ghDist_le_ghpDistance`, for the comparison using an infimum over ambient spaces. Here both
  distances are compared using `TauCeti.IsMetricCoupling`.
-/

public section

open MeasureTheory Set Metric GromovHausdorff
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*}

/-- The Gromov–Prokhorov distance of two measures is at most their extended
Gromov–Hausdorff–Prokhorov distance, for arbitrary measures on extended pseudometric spaces. -/
theorem gromovProkhorovEDist_le_ghpEDist [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) :
    gromovProkhorovEDist μ ν ≤ ghpEDist μ ν := by
  refine le_ghpEDist_iff.mpr fun f hf ↦ ?_
  rw [ghpCost_def]
  exact (gromovProkhorovEDist_le_levyProkhorovEDist_map_inl_inr hf μ ν).trans le_add_self

/-- **Masses of balls in two close spaces.** If the Gromov–Hausdorff–Prokhorov distance of `μ` and
`ν` is less than `δ`, then the mass of every ball of radius `r + 2 * δ` in the second space, plus
`δ`, is at least the mass of some ball of radius `r` in the first. The centre is any point of the
second space, in the support of `ν` or not. -/
theorem exists_measure_eball_le_of_ghpEDist_lt [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {δ : ℝ≥0∞} (h : ghpEDist μ ν < δ) (r : ℝ≥0∞) (y : Y) :
    ∃ x, μ (eball x r) ≤ ν (eball y (r + 2 * δ)) + δ := by
  obtain ⟨f, hf, hfδ⟩ := ghpEDist_lt_iff.1 h
  obtain ⟨x, hx⟩ := iInf_lt_iff.1 ((hf.iInf_left_le_ghpCost μ ν y).trans_lt hfδ)
  rw [ghpCost_def] at hfδ
  obtain ⟨hle, -⟩ := measure_le_of_levyProkhorovEDist_map_inl_inr_lt hf (le_add_self.trans_lt hfδ)
  refine ⟨x, (hle _ measurableSet_eball).trans ?_⟩
  gcongr
  rintro y' ⟨x', hx', hxy'⟩
  calc edist y' y ≤ f x' y' + f x' y := hf.edist_right_le x' y' y
    _ ≤ f x' y' + (edist x' x + f x y) := by gcongr; exact hf.le_edist_add_left x' x y
    _ < δ + (r + δ) := ENNReal.add_lt_add hxy' (ENNReal.add_lt_add hx' hx)
    _ = r + 2 * δ := by ring

section Comparison

variable [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y]

/-- The Gromov–Hausdorff distance of the whole carriers bounds the extended
Gromov–Hausdorff–Prokhorov distance from below, even for infinite measures. -/
theorem ofReal_ghDist_le_ghpEDist (μ : Measure X) (ν : Measure Y) :
    ENNReal.ofReal (ghDist X Y) ≤ ghpEDist μ ν := by
  refine le_ghpEDist_iff.mpr fun _ hf ↦ ?_
  rw [ghpCost_def]
  exact hf.ofReal_ghDist_le_hausdorffEDist.trans le_self_add

/-- Ignoring both measures costs at most the larger of their masses in addition to the
Gromov–Hausdorff distance of the carriers. -/
theorem ghpEDist_le_ofReal_ghDist_add_max_measure_univ (μ : Measure X) (ν : Measure Y) :
    ghpEDist μ ν ≤ ENNReal.ofReal (ghDist X Y) + max (μ univ) (ν univ) := by
  rw [ofReal_ghDist_eq_iInf_hausdorffEDist, ENNReal.iInf₂_add]
  refine le_iInf₂ fun _ hf ↦ (ghpEDist_le_ghpCost hf μ ν).trans ?_
  let := hf.pseudoEMetricSpace
  rw [ghpCost_def]
  refine add_le_add le_rfl ?_
  simpa only [Measure.map_apply measurable_inl .univ, Measure.map_apply measurable_inr .univ,
    preimage_univ] using levyProkhorovEDist_le_max_measure_univ (μ.map Sum.inl) (ν.map Sum.inr)

/-- Forgetting the measures cannot increase the distance between compact metric spaces
carrying finite measures. -/
theorem ghDist_le_ghpDist (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : ghDist X Y ≤ ghpDist μ ν := by
  have h : ghpEDist μ ν ≠ ∞ := ne_top_of_le_ne_top (by simp [measure_ne_top])
    (ghpEDist_le_ofReal_ghDist_add_max_measure_univ μ ν)
  rw [ghpDist_def]
  exact (ENNReal.ofReal_le_iff_le_toReal h).mp (ofReal_ghDist_le_ghpEDist μ ν)

/-- The diameters of the whole carriers differ by at most twice the
Gromov–Hausdorff–Prokhorov distance. -/
theorem abs_diam_sub_diam_le_two_mul_ghpDist (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    |diam (univ : Set X) - diam (univ : Set Y)| ≤ 2 * ghpDist μ ν :=
  (abs_diam_sub_diam_le_two_mul_ghDist X Y).trans
    (mul_le_mul_of_nonneg_left (ghDist_le_ghpDist μ ν) zero_le_two)

end Comparison

/-- The distance from a compact space with unit mass at `x` to a one-point probability space is
its radius about `x` capped at half its diameter plus one. The cap is the cost of comparing the
carriers without matching their atoms. -/
theorem ghpEDist_dirac_dirac_of_subsingleton [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MetricSpace Y] [Subsingleton Y] [MeasurableSpace Y]
    (x : X) (y : Y) :
    ghpEDist (Measure.dirac x) (Measure.dirac y) =
      min (⨆ z, edist x z) (ENNReal.ofReal (diam (univ : Set X) / 2) + 1) := by
  have : Nonempty X := ⟨x⟩
  have : Nonempty Y := ⟨y⟩
  rw [← ghDist_eq_diam_div_two_of_subsingleton X Y]
  refine le_antisymm (le_min ?_ ?_) ?_
  · -- Glue the point at the atom.
    refine (ghpEDist_le_ghpCost (isMetricCoupling_edist_add_edist x y) _ _).trans ?_
    rw [ghpCost_dirac_dirac, IsMetricCoupling.hausdorffEDist_range_inl_inr]
    simp only [ciInf_subsingleton y, ciSup_subsingleton y, edist_self, add_zero,
      min_eq_left (zero_le_one : (0 : ℝ≥0∞) ≤ 1)]
    exact max_le le_rfl iInf_le_iSup
  · simpa using ghpEDist_le_ofReal_ghDist_add_max_measure_univ (Measure.dirac x) (Measure.dirac y)
  · refine le_ghpEDist_iff.mpr fun f hf ↦ ?_
    rw [ghpCost_dirac_dirac, ← min_add_add_left]
    refine min_le_min ?_ (add_le_add hf.ofReal_ghDist_le_hausdorffEDist le_rfl)
    rw [hf.hausdorffEDist_range_inl_inr, add_comm]
    refine iSup_le fun z ↦ (hf.edist_left_le x z y).trans (add_le_add le_rfl ?_)
    simp only [ciInf_subsingleton y]
    exact (le_iSup (fun z ↦ f z y) z).trans (le_max_left _ _)

/-- The closed unit interval with the point mass at `0` is at Gromov–Hausdorff–Prokhorov distance
`1` from a point. The Gromov–Hausdorff distance of the carriers is only `1 / 2`
(`TauCeti.ghDist_unitInterval_unit`). -/
@[simp]
theorem ghpEDist_dirac_zero_unitInterval_unit :
    ghpEDist (Measure.dirac (0 : unitInterval)) (Measure.dirac ()) = 1 := by
  rw [ghpEDist_dirac_dirac_of_subsingleton, unitInterval.iSup_edist_zero, min_eq_left le_add_self]

end TauCeti
