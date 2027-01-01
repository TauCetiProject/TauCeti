/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Nesting
import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Time
import TauCeti.Examples.Analysis.SierpinskiGasket.CrossingTime

/-!
# The random walks on the Sierpiński gasket watched on coarser levels

Worked values for the walk on the level-`n` graph of the Sierpiński gasket watched on the vertices
of a level `m < n`, from
`TauCeti.SierpinskiGasket.walkLaw_real_disjointHits_one_eq_and_skeleton_one_eq`.

* `(m, n) = (0, 2)`: from a corner, the walk first reaches another corner at time `4` and at a given
  one of the two with probability `(1/64) / 2 = 1/128`.
* `(m, n) = (1, 3)`: from a vertex of level `1` that is not a corner, the walk first reaches another
  vertex of level `1` at time `4` and at a given one of its four neighbours there with probability
  `(1/64) / 4 = 1/256`.
* `(m, n) = (0, 3)`: from a corner, the walk first reaches another corner at time `8` and at a given
  one of the two with probability `(1/16384) / 2 = 1/32768`.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, (2.9) and Proposition 2.17.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability TauCeti.SierpinskiGasket

namespace TauCeti.Examples.SierpinskiGasketNesting

/-- On the level-`2` graph, the walk from `p₀` first reaches another corner at time `4` and at `p₁`
with probability `1/128`. -/
example : (walkLaw 2 (cornerVertex 2 0)).real {ω | disjointHits (levelSet 0 2) ω 1 = (4 : ℕ) ∧
    ((skeleton (levelSet 0 2) ω 1 : ↥(vertices 2)) : Plane) = corner 1} = 1 / 128 := by
  have h4 := SierpinskiGasketCrossingTime.walkLaw_two_real_crossingTime_values.1
  rw [walkLaw_real_crossingTime_eq] at h4
  rw [walkLaw_real_disjointHits_one_eq_and_skeleton_one_eq (Nat.zero_le 2)
    (by simp [neighbors_zero_corner]), h4, coe_cornerVertex, card_neighbors_corner]
  norm_num

/-- On the level-`3` graph, the walk from a vertex `x` of level `1` other than a corner first
reaches another vertex of level `1` at time `4` and at a given neighbour `z` of `x` with probability
`1/256`. -/
example {x : ↥(vertices 3)} (hx : (x : Plane) ∉ vertices 0) {z : Plane} (hz : z ∈ neighbors 1 x) :
    (walkLaw 3 x).real {ω | disjointHits (levelSet 1 3) ω 1 = (4 : ℕ) ∧
      ((skeleton (levelSet 1 3) ω 1 : ↥(vertices 3)) : Plane) = z} = 1 / 256 := by
  have h4 := SierpinskiGasketCrossingTime.walkLaw_two_real_crossingTime_values.1
  rw [walkLaw_real_crossingTime_eq] at h4
  rw [walkLaw_real_disjointHits_one_eq_and_skeleton_one_eq (by norm_num) hz, h4,
    card_neighbors_of_notMem_vertices_zero (mem_vertices_of_mem_neighbors hz) hx]
  norm_num

/-- On the level-`3` graph, the walk from `p₀` first reaches another corner at time `8` and at `p₁`
with probability `1/32768`. -/
example : (walkLaw 3 (cornerVertex 3 0)).real {ω | disjointHits (levelSet 0 3) ω 1 = (8 : ℕ) ∧
    ((skeleton (levelSet 0 3) ω 1 : ↥(vertices 3)) : Plane) = corner 1} = 1 / 32768 := by
  have h8 := SierpinskiGasketCrossingTime.walkLaw_three_real_crossingTime_eq_eight
  rw [walkLaw_real_crossingTime_eq] at h8
  rw [walkLaw_real_disjointHits_one_eq_and_skeleton_one_eq (Nat.zero_le 3)
    (by simp [neighbors_zero_corner]), h8, coe_cornerVertex, card_neighbors_corner]
  norm_num

end TauCeti.Examples.SierpinskiGasketNesting
