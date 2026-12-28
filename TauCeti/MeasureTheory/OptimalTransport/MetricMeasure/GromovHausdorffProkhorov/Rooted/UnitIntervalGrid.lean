/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov.UnitIntervalGrid
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Estimates
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Uniform grids approximate the unit interval for the rooted distance

The grid `{0, 1/n, …, 1}` with its uniform measure is close to `[0, 1]` with Lebesgue measure for
the rooted Gromov–Hausdorff–Prokhorov distance, when both are rooted at the same point of the grid.
So the grids rooted at points that tend to `y` converge to `[0, 1]` rooted at `y`.

Forgetting the roots, by `TauCeti.ghpEDist_le_rootedGHPEDist`, gives the same bound for the
Gromov–Hausdorff–Prokhorov distance. For the Gromov–Prokhorov distance, which does not see the
carriers, the bound is `TauCeti.unitInterval.gromovProkhorovEDist_volume_uniformOn_closedGrid_le`.

## Main results

* `TauCeti.unitInterval.rootedGHPEDist_uniformOn_closedGrid_volume_le`: the rooted distance is at
  most `2 / (n + 1)`.
* `TauCeti.unitInterval.tendsto_toRootedGHPSpace_closedGrid`: the grids with roots tending to `y`
  converge to `[0, 1]` rooted at `y`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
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

/-- If the roots `x n` of the grids of `n + 1` equally spaced points of `[0, 1]` tend to `y`, the
grids with their uniform measures converge to `[0, 1]` with Lebesgue measure, rooted at `y`, in the
rooted Gromov–Hausdorff–Prokhorov space. -/
theorem tendsto_toRootedGHPSpace_closedGrid {x : ∀ n, range (closedGridPoint n)} {y : I}
    (hx : Tendsto (fun n ↦ (x n : I)) atTop (𝓝 y)) :
    Tendsto (fun n ↦ toRootedGHPSpace (range (closedGridPoint n)) (x n)
      (uniformOn univ).toProbabilityMeasure) atTop
      (𝓝 (toRootedGHPSpace I y (volume : Measure I).toProbabilityMeasure)) := by
  refine ((continuous_toRootedGHPSpace.tendsto (y, (volume : Measure I).toProbabilityMeasure)).comp
    (hx.prodMk_nhds tendsto_const_nhds)).congr_dist ?_
  refine squeeze_zero (g := fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) (fun _ ↦ dist_nonneg)
    (fun n ↦ (edist_le_ofReal (by positivity)).1 ?_)
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, edist_comm,
    Function.comp_apply, edist_toRootedGHPSpace, Measure.coe_toProbabilityMeasure,
    Measure.coe_toProbabilityMeasure]
  exact rootedGHPEDist_uniformOn_closedGrid_volume_le n (x n)

end TauCeti.unitInterval
