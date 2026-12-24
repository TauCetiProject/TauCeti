/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance
public import TauCeti.Topology.MetricSpace.RoundUp
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling

/-!
# Rounding distances up and the Gromov–Hausdorff–Prokhorov distance

Rounding all distances of a pseudometric space up to multiples of a mesh `h > 0`
(`PseudoMetricSpace.roundUp`), and keeping the measure, moves the space by at most `h` in
Gromov–Hausdorff–Prokhorov distance. The σ-algebra and the measure are arbitrary.

## Main results

* `MeasureTheory.Measure.ghpEDist_roundUp_le`: the bound by `h`.
-/

public section

open MeasureTheory Set Metric TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

/-- Rounding all distances of a pseudometric space up to multiples of `h`, and keeping the measure,
moves the space by at most `h` in Gromov–Hausdorff–Prokhorov distance. -/
theorem ghpEDist_roundUp_le {X : Type*} [m : PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {h : ℝ} (hh : 0 < h) :
    @ghpEDist X X m.toPseudoEMetricSpace _ (m.roundUp hh).toPseudoEMetricSpace _ μ μ ≤
      ENNReal.ofReal h := by
  have h2 : 2 * ENNReal.ofReal (h / 2) = ENNReal.ofReal h := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ h two_ne_zero]
  -- The graph of the identity, from the given distance to the rounded one, has distortion `≤ h`.
  have hdis : @distortion X X m (m.roundUp hh) (Function.graph id) ≤
      2 * ENNReal.ofReal (h / 2) := by
    rw [@distortion_le_iff X X m (m.roundUp hh), h2]
    rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
    obtain rfl : x = x' := Function.mem_graph.1 hx
    obtain rfl : y = y' := Function.mem_graph.1 hy
    exact ENNReal.ofReal_le_ofReal <| abs_sub_le_iff.2
      ⟨by linarith [m.dist_le_dist_roundUp hh x y], by linarith [m.dist_roundUp_lt_add hh x y]⟩
  -- In the coupling given by this graph the two copies of a point are at distance `h / 2`.
  have hd := @isMetricCoupling_biInf_of_distortion_le X X m (m.roundUp hh) _ _ hdis
  have hself (x : X) := @ENNReal.biInf_edist_add_add_edist_eq_of_mem X X
    m.toPseudoEMetricSpace (m.roundUp hh).toPseudoEMetricSpace
    (Function.graph id) x x (ENNReal.ofReal (h / 2)) (Function.mem_graph.2 rfl)
  refine (@ghpEDist_le_ghpCost X X m.toPseudoEMetricSpace _ (m.roundUp hh).toPseudoEMetricSpace _
    _ hd μ μ).trans ?_
  rw [@ghpCost_def X X m.toPseudoEMetricSpace _ (m.roundUp hh).toPseudoEMetricSpace, ← h2, two_mul]
  exact add_le_add (@hausdorffEDist_le_of_isCorrespondence X X m (m.roundUp hh) _
      (isCorrespondence_graph Function.surjective_id) _ hdis)
    (@levyProkhorovEDist_map_le_of_edist_le X (X ⊕ X) _
      (@IsMetricCoupling.pseudoEMetricSpace X X m.toPseudoEMetricSpace
        (m.roundUp hh).toPseudoEMetricSpace _ hd) _ μ _ _ measurable_inl.aemeasurable
      measurable_inr.aemeasurable _ (.of_forall fun x ↦
        ((@IsMetricCoupling.pseudoEMetricSpace_edist_inl_inr X X m.toPseudoEMetricSpace
          (m.roundUp hh).toPseudoEMetricSpace _ hd x x).trans (hself x)).le))

end MeasureTheory.Measure
