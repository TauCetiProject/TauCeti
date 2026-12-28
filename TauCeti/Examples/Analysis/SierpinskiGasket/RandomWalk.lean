/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Basic
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.CrossingLaw

/-!
# The random walks on the level graphs of the Sierpiński gasket: worked values

Worked values of the simple random walk on the level graphs of the Sierpiński gasket and of its
crossing-time law `ν`.

* *Transition probabilities.* From a corner the walk moves to each of its two neighbours with
  probability `1/2` (`walk_cornerVertex_apply_singleton`), and from any other vertex to each of its
  four neighbours with probability `1/4` (`walk_apply_singleton_of_notMem_vertices_zero`).
* *The crossing-time law.* `ν {0} = ν {1} = 0`, `ν {2} = 1/4`, `ν {3} = 3/16` and `ν {4} = 9/64`
  (`crossingLaw_real_singleton_values`): a crossing of the level-one graph takes at least two
  steps, and takes exactly two with probability `1/4`.
* *The generating function.* `Ψ(0) = 0` and `Ψ(1) = 1` (`pgf_crossingLaw_zero`,
  `pgf_crossingLaw_one`).

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, Lemma 2.16.
-/

public section

noncomputable section

open MeasureTheory TauCeti.SierpinskiGasket TauCeti.Probability

namespace TauCeti.Examples.SierpinskiGasketRandomWalk

/-- From a corner, the walk moves to each of its two neighbours with probability `1/2`. -/
theorem walk_cornerVertex_apply_singleton (n : ℕ) (i : Fin 3) {y : ↥(vertices n)}
    (hy : s(corner i, (y : Plane)) ∈ edges n) :
    (levelNetwork n).walk (cornerVertex n i) {y} = 2⁻¹ := by
  rw [levelNetwork_walk_apply_singleton]
  simp [hy, card_neighbors_corner]

/-- From a vertex other than the three corners, the walk moves to each of its four neighbours with
probability `1/4`. -/
theorem walk_apply_singleton_of_notMem_vertices_zero {n : ℕ} {x y : ↥(vertices n)}
    (hx : (x : Plane) ∉ vertices 0) (hy : s((x : Plane), y) ∈ edges n) :
    (levelNetwork n).walk x {y} = 4⁻¹ := by
  rw [levelNetwork_walk_apply_singleton]
  simp [hy, card_neighbors_of_notMem_vertices_zero x.property hx]

/-- The first masses of the crossing-time law: `ν {0} = ν {1} = 0`, `ν {2} = 1/4`,
`ν {3} = 3/16` and `ν {4} = 9/64`. -/
theorem crossingLaw_real_singleton_values :
    crossingLaw.real {0} = 0 ∧ crossingLaw.real {1} = 0 ∧ crossingLaw.real {2} = 1 / 4 ∧
      crossingLaw.real {3} = 3 / 16 ∧ crossingLaw.real {4} = 9 / 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [measureReal_def, crossingLaw_singleton_of_lt_two (k := 0) (by norm_num)]
  · simp [measureReal_def, crossingLaw_singleton_of_lt_two (k := 1) (by norm_num)]
  · rw [crossingLaw_real_singleton_add_two 0]
    norm_num
  · rw [crossingLaw_real_singleton_add_two 1]
    norm_num
  · rw [crossingLaw_real_singleton_add_two 2]
    norm_num

/-- The generating function of the crossing-time law vanishes at `0`: `ν {0} = 0`. -/
theorem pgf_crossingLaw_zero : pgf id crossingLaw 0 = 0 := by
  rw [pgf_crossingLaw (by norm_num)]
  norm_num

/-- The generating function of the crossing-time law is `1` at `1`: `ν` is a probability
measure. -/
theorem pgf_crossingLaw_one : pgf id crossingLaw 1 = 1 := by
  rw [pgf_crossingLaw (by norm_num)]
  norm_num

end TauCeti.Examples.SierpinskiGasketRandomWalk
