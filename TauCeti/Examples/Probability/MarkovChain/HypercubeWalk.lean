/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

import Mathlib.Tactic.NormNum
import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk
import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk.Spectrum

/-!
# Examples for the lazy random walk on the hypercube

On the square, the bound `n (1 - 1/n) ^ t` for the separation distance is attained after two steps:
the two picks miss a coordinate exactly when they agree, which has probability `1/2`. The bottleneck
ratio of the walk on the square is `1/4` and its spectral gap is `1/2`, so the upper bound
`γ ≤ 2 Φ⋆` of Cheeger's inequality is attained. After two steps the walk on the square is back at
its starting point with probability `3/8`.

On the hypercube of dimension `0`, which is a point, there is no coordinate to pick, so the kernel
is zero: without the hypothesis `n ≥ 1` it is not Markov.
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

/-- On the square, `Φ⋆ = 1/4` and `γ = 1/2`: the upper bound in Cheeger's inequality is attained. -/
example : (hypercubeWalk 2).bottleneckRatio (uniformOn Set.univ) = 1 / 4 ∧
    (hypercubeWalk 2).spectralGap (uniformOn Set.univ) = 1 / 2 ∧
    (hypercubeWalk 2).spectralGap (uniformOn Set.univ) =
      2 * (hypercubeWalk 2).bottleneckRatio (uniformOn Set.univ) := by
  rw [bottleneckRatio_hypercubeWalk, spectralGap_hypercubeWalk]
  norm_num

/-- On the square, the probability of return after two steps is
`(1 + 2 (1/2)² + 0) / 4 = 3/8`. -/
example (x : Fin 2 → Bool) : ((hypercubeWalk 2 ^ 2) x).real {x} = 3 / 8 := by
  rw [measureReal_pow_hypercubeWalk_singleton_self]
  norm_num [Finset.sum_range_succ]

/-- On the hypercube of dimension `0` the kernel is zero, so it is not Markov. -/
example : ¬ IsMarkovKernel (hypercubeWalk 0) := fun h ↦ by
  have h1 := h.isProbabilityMeasure (fun i ↦ i.elim0)
  rw [hypercubeWalk_apply, Set.univ_eq_empty_iff.2 inferInstance, uniformOn_empty_meas,
    Measure.map_zero] at h1
  exact h1.ne_zero _ rfl
