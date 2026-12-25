/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Distance
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov.UnitIntervalGrid
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Estimates
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Uniform grids approximate the unit interval for the rooted distance

The grid `{0, 1/n, …, 1}` with its uniform measure is close to `[0, 1]` with Lebesgue measure for
the rooted Gromov–Hausdorff–Prokhorov distance, when both are rooted at the same point of the grid.
Forgetting the roots, by `TauCeti.ghpEDist_le_rootedGHPEDist`, gives the same bound for the
Gromov–Hausdorff–Prokhorov distance. For the Gromov–Prokhorov distance, which does not see the
carriers, the bound is `TauCeti.unitInterval.gromovProkhorovEDist_volume_uniformOn_closedGrid_le`.

## Main results

* `TauCeti.unitInterval.rootedGHPEDist_uniformOn_closedGrid_volume_le`: the rooted distance is at
  most `2 / (n + 1)`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace TauCeti.unitInterval

/-- The `n + 1` equally spaced points of `[0, 1]` with their uniform measure are at rooted
Gromov–Hausdorff–Prokhorov distance at most `2 / (n + 1)` from `[0, 1]` with Lebesgue measure, both
being rooted at the same point `x₀` of the grid. For `n = 0` the grid is the one point `0`. -/
theorem rootedGHPEDist_uniformOn_closedGrid_volume_le (n : ℕ) (x₀ : range (closedGridPoint n)) :
    rootedGHPEDist (uniformOn (univ : Set (range (closedGridPoint n)))) (volume : Measure I)
      x₀ (x₀ : I) ≤ 2 * ENNReal.ofReal (1 / (n + 1)) := by
  have h := measurable_subtypeVal.aemeasurable.rootedGHPEDist_le_of_approx
    (μ := uniformOn (univ : Set (range (closedGridPoint n)))) (ν := (volume : Measure I)) (δ := 0)
    (r := ENNReal.ofReal (1 / (n + 1))) (ρ := ENNReal.ofReal (1 / (n + 1)))
    (by simp [Subtype.dist_eq]) (fun t ↦ ?_) ?_ x₀
  · simpa [two_mul] using h
  · let u : range (closedGridPoint n) := ⟨_, mem_range_self (cellFin (n + 1) t)⟩
    exact (Metric.infEDist_le_edist_of_mem (mem_range_self u)).trans
      ((edist_le_ofReal (by positivity)).2 (dist_closedGridPoint_cellFin_le n t))
  · rw [map_subtypeVal_uniformOn_univ, levyProkhorovEDist_comm]
    exact levyProkhorovEDist_volume_uniformOn_closedGrid_le n

end TauCeti.unitInterval
