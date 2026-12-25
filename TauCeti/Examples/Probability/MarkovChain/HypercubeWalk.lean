/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk
import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk.Cutoff

/-!
# Examples for the lazy random walk on the hypercube

On the square, the bound `n (1 - 1/n) ^ t` for the separation distance is attained after two steps:
the two picks miss a coordinate exactly when they agree, which has probability `1/2`. On the
hypercube of dimension `0`, which is a point, there is no coordinate to pick, so the kernel is zero:
without the hypothesis `n ≥ 1` it is not Markov.

The Fourier coefficient of the increment law at the set of all coordinates vanishes. In dimension
`1` this is the only coefficient that enters the upper bound for the distance to stationarity, so
the walk is exactly uniform after one step. On the square, the bound gives `4 d(1) ^ 2 ≤ 1/2`.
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

/-- The Fourier coefficient of the increment law at the set of all coordinates is `0`. -/
example (n : ℕ) [NeZero n] :
    ∫ x, TauCeti.walsh Finset.univ x ∂(hypercubeIncrementLaw n) = 0 := by
  simp [integral_walsh_hypercubeIncrementLaw, NeZero.ne]

/-- In dimension `1` the walk is uniform after one step. -/
example : (hypercubeWalk 1).tvToStationary (uniformOn Set.univ) 1 = 0 := by
  have h := four_mul_sq_tvToStationary_hypercubeWalk_le_sum 1 1
  norm_num at h
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))

/-- After one step on the square, the Fourier bound for the distance to stationarity is `1/2`. -/
example : 4 * (hypercubeWalk 2).tvToStationary (uniformOn Set.univ) 1 ^ 2 ≤ 1 / 2 := by
  refine (four_mul_sq_tvToStationary_hypercubeWalk_le_sum 2 1).trans_eq ?_
  norm_num [Finset.sum_Icc_succ_top]
