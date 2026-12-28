/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.SierpinskiGasket.Neighbors
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk

/-!
# Random walks on the level graphs of the Sierpiński gasket

All edges of the level-`n` network of the gasket have the same conductance, so its random walk is
the simple random walk on the level-`n` graph: from a vertex it moves to each of the neighbours with
the same probability.

## Main results

* `TauCeti.SierpinskiGasket.integral_levelNetwork_walk`: one step of the walk averages a function
  over the neighbours.
-/

public section

open MeasureTheory

namespace TauCeti.SierpinskiGasket

/-- The mean of a function of the plane after one step of the walk of the level network from `x` is
its mean over the neighbours of `x`. -/
theorem integral_levelNetwork_walk (n : ℕ) (f : Plane → ℝ) (x : ↥(vertices n)) :
    ∫ y, f y ∂(levelNetwork n).walk x =
      (∑ y ∈ neighbors n x, f y) / (neighbors n x).card := by
  classical
  have hc : (0 : ℝ) < (neighbors n x).card := Nat.cast_pos.2 (card_neighbors_pos x.property)
  rw [(levelNetwork n).integral_walk (fun y : ↥(vertices n) ↦ f y)
    (by rw [levelNetwork_weight]; positivity), levelNetwork_weight, finsum_eq_sum_of_fintype]
  simp only [levelNetwork_cond, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_filter_mem_edges_eq_sum_neighbors,
    mul_div_mul_left _ _ (by positivity)]

end TauCeti.SierpinskiGasket
