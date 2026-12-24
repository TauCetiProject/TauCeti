/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance
public import TauCeti.Topology.MetricSpace.RoundUp
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Parametrization
import TauCeti.Topology.EMetricSpace.Basic

/-!
# Rounding distances up and the Gromov–Hausdorff–Prokhorov distance

Rounding all distances of a pseudometric space up to multiples of a mesh `h > 0`
(`PseudoMetricSpace.roundUp`), and keeping the measure, moves the space by at most `h` in
Gromov–Hausdorff–Prokhorov distance. The σ-algebra and the measure are arbitrary.

## Main results

* `MeasureTheory.Measure.ghpEDist_roundUp_le`: the bound by `h`.
-/

public section

open TauCeti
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
  have hdist (x y : X) : |m.dist x y - (m.roundUp hh).dist x y| ≤ h := abs_sub_le_iff.2
    ⟨by linarith [m.dist_le_dist_roundUp hh x y], by linarith [m.dist_roundUp_lt_add hh x y]⟩
  -- The identity parametrizes both spaces, and the two distances differ by at most `h`.
  have hmap := @AEMeasurable.ghpEDist_map_le_of_denseRange X X X _ _ _
    m.toPseudoEMetricSpace (m.roundUp hh).toPseudoEMetricSpace μ id id
    aemeasurable_id aemeasurable_id (@denseRange_id X m.toUniformSpace.toTopologicalSpace)
    (@denseRange_id X (m.roundUp hh).toUniformSpace.toTopologicalSpace) (ENNReal.ofReal (h / 2))
    fun x y ↦ by
      rw [h2]
      exact (@ofReal_abs_dist_sub_dist_eq_edist_edist X X m (m.roundUp hh) x y x y).symm.trans_le
        (ENNReal.ofReal_le_ofReal (hdist x y))
  rwa [Measure.map_id, h2] at hmap

end MeasureTheory.Measure
