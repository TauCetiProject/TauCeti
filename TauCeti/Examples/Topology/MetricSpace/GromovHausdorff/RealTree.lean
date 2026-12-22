/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.AddCircle
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov.UnitIntervalGrid
public import TauCeti.Topology.MetricSpace.GromovHausdorff.RealTree
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# The compact real trees do not form an open set

Two sequences of compact spaces that are not real trees converge to a real tree for the
Gromov–Hausdorff distance:

* the grids `{0, 1/n, …, 1}`, for `n ≥ 1`, which are not connected, converge to `[0, 1]`;
* the circles of positive length tending to `0`, with their arc-length metric, which fail the
  four-point condition at four points a quarter turn apart, converge to a point.

So the set of compact real trees, which is closed by `TauCeti.isClosed_setOf_isRealTree_ghSpace`,
is not open.
-/

public section

open Filter GromovHausdorff Metric Set Topology
open scoped unitInterval

namespace TauCeti.Examples.GromovHausdorffRealTree

/-! ### Grids -/

/-- The grid `{0, 1/n, …, 1}` in `[0, 1]` for `n ≥ 1`; for `n = 0` it is `{0}`. -/
abbrev Grid (n : ℕ) : Type := range (unitInterval.closedGridPoint n)

/-- For `n ≥ 1` the grid is not a real tree: it is finite with at least two points, hence not
connected. -/
theorem not_isRealTree_grid {n : ℕ} (hn : n ≠ 0) : ¬ IsRealTree (Grid n) := fun h ↦ by
  have := h.pathConnectedSpace
  have : Subsingleton (Grid n) := subsingleton_of_preconnected_totallyDisconnected
  have : NeZero n := ⟨hn⟩
  have h01 := (unitInterval.closedGridPoint_injective n).eq_iff.1 (congrArg Subtype.val
    (Subsingleton.elim (⟨_, mem_range_self 0⟩ : Grid n) ⟨_, mem_range_self (Fin.last n)⟩))
  exact hn (Fin.last_eq_zero_iff.1 h01.symm)

/-- The grid is at Gromov–Hausdorff distance at most `1 / (n + 1)` from `[0, 1]`. -/
theorem ghDist_grid_le (n : ℕ) : ghDist (Grid n) I ≤ 1 / ((n : ℝ) + 1) := by
  refine (ghDist_le_hausdorffDist isometry_subtypeVal isometry_id).trans
    (hausdorffDist_le_of_mem_dist (by positivity) (fun x _ ↦ ⟨x, mem_range_self x, ?_⟩)
      fun x _ ↦ ⟨_, mem_range_self ⟨_, mem_range_self _⟩,
        unitInterval.dist_closedGridPoint_cellFin_le n x⟩)
  rw [dist_self]
  positivity

/-- The grids converge to `[0, 1]`. -/
theorem tendsto_ghDist_grid : Tendsto (fun n ↦ ghDist (Grid n) I) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ ghDist_nonneg) ghDist_grid_le tendsto_one_div_add_atTop_nhds_zero_nat

/-- The set of compact real trees is not open. -/
example : ¬ IsOpen {p : GHSpace | IsRealTree p.Rep} := fun h ↦ by
  have hI : toGHSpace I ∈ {p : GHSpace | IsRealTree p.Rep} :=
    isRealTree_rep_toGHSpace_iff.2 (isRealTree_Icc zero_le_one)
  have hlim : Tendsto (fun n ↦ toGHSpace (Grid n)) atTop (𝓝 (toGHSpace I)) :=
    tendsto_toGHSpace_iff.2 tendsto_ghDist_grid
  obtain ⟨n, hn, hn0⟩ := ((hlim.eventually_mem (h.mem_nhds hI)).and (eventually_ne_atTop 0)).exists
  exact not_isRealTree_grid hn0 (isRealTree_rep_toGHSpace_iff.1 hn)

/-! ### Circles -/

/-- The circle of period `p ≠ 0` is not a real tree: the four-point condition fails at the four
points `0, p/2, p/4, 3p/4`, whose three sums of opposite distances are `|p|`, `|p|/2` and
`|p|/2`. -/
example {p : ℝ} (hp : p ≠ 0) : ¬ IsRealTree (AddCircle p) := fun h ↦ by
  have hpos : 0 < |p| := abs_pos.2 hp
  have hd {x y d : ℝ} (hxy : |x - y| = d) (hdp : d ≤ |p| / 2) : dist (x : AddCircle p) y = d := by
    rw [← hxy, AddCircle.dist_coe_eq_abs_sub_iff hp, hxy]
    exact hdp
  -- a representative of `3p/4` close to `0`
  have h34 : ((3 * p / 4 : ℝ) : AddCircle p) = ((-(p / 4) : ℝ) : AddCircle p) := by
    rw [← AddCircle.coe_add_period p (-(p / 4))]
    congr 1
    ring
  -- opposite points are at distance `|p|/2`, neighbours at distance `|p|/4`
  have h₁ : dist ((0 : ℝ) : AddCircle p) (p / 2 : ℝ) = |p| / 2 := hd (by grind) le_rfl
  have h₂ : dist ((p / 4 : ℝ) : AddCircle p) (3 * p / 4 : ℝ) = |p| / 2 := hd (by grind) le_rfl
  have h₃ : dist ((0 : ℝ) : AddCircle p) (p / 4 : ℝ) = |p| / 4 := hd (by grind) (by linarith)
  have h₄ : dist ((p / 2 : ℝ) : AddCircle p) (3 * p / 4 : ℝ) = |p| / 4 :=
    hd (by grind) (by linarith)
  have h₅ : dist ((0 : ℝ) : AddCircle p) (3 * p / 4 : ℝ) = |p| / 4 :=
    h34 ▸ hd (by grind) (by linarith)
  have h₆ : dist ((p / 2 : ℝ) : AddCircle p) (p / 4 : ℝ) = |p| / 4 := hd (by grind) (by linarith)
  have h4 := h.fourPointCondition.dist_add_dist_le_max ((0 : ℝ) : AddCircle p) (p / 2 : ℝ)
    (p / 4 : ℝ) (3 * p / 4 : ℝ)
  rw [h₁, h₂, h₃, h₄, h₅, h₆, max_self] at h4
  linarith

/-- Circles whose lengths tend to `0` converge to a point, which is a real tree. -/
example {p : ℕ → ℝ} [∀ n, Fact (0 < p n)] (hp : Tendsto p atTop (𝓝 0)) :
    IsRealTree (Icc (0 : ℝ) 0) ∧
      Tendsto (fun n ↦ ghDist (AddCircle (p n)) (Icc (0 : ℝ) 0)) atTop (𝓝 0) := by
  refine ⟨isRealTree_Icc le_rfl, ?_⟩
  simpa only [ghDist_eq_diam_div_two_of_subsingleton, AddCircle.diam_univ, abs_zero, zero_div]
    using (hp.abs.div_const 2).div_const 2

end TauCeti.Examples.GromovHausdorffRealTree
