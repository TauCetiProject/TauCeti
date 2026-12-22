/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk

/-!
# Examples for the lazy random walk on the hypercube

On the square, the bound `n (1 - 1/n) ^ t` for the separation distance is attained after two steps:
the two picks miss a coordinate exactly when they agree, which has probability `1/2`. On the
hypercube of dimension `0`, which is a point, there is no coordinate to pick, so the kernel is zero
and the hypothesis `n ≥ 1` of the results cannot be dropped.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability

/-- After two steps on the square, the separation distance is `1/2` from every vertex. -/
example (x : Fin 2 → Bool) : (hypercubeWalk 2).sepDist (uniformOn Set.univ) x 2 = 1 / 2 := by
  rw [sepDist_hypercubeWalk_eq]
  norm_num [Finset.sum_range_succ]

/-- After two steps on the square, the bound for the separation distance is an equality. -/
example (x : Fin 2 → Bool) : (hypercubeWalk 2).sepDist (uniformOn Set.univ) x 2 =
    (2 : ℕ) * (1 - 1 / ((2 : ℕ) : ℝ)) ^ 2 := by
  rw [sepDist_hypercubeWalk_eq]
  norm_num [Finset.sum_range_succ]

/-- On the hypercube of dimension `0` the kernel is zero, so it is not Markov. -/
example : ¬ IsMarkovKernel (hypercubeWalk 0) := fun h ↦ by
  have h1 := h.isProbabilityMeasure (fun i ↦ i.elim0)
  rw [hypercubeWalk_apply, Set.univ_eq_empty_iff.2 inferInstance, uniformOn_empty_meas,
    Measure.map_zero] at h1
  exact h1.ne_zero _ rfl
