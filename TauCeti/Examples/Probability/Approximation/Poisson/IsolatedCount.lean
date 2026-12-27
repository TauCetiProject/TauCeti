/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.IsolatedCount
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# The Poisson approximation of the isolated-vertex count is attained on one vertex

The graph on one vertex has exactly one isolated vertex, whatever `p` is. The mean of the count is
`1`, and the bound of `TauCeti.Probability.tvDist_isolatedCount_le` is `2 (1 - e^(-1))`, the exact
total variation distance between the point mass at `1` and the Poisson law with mean `1`. So the
factor `2` in that bound cannot be lowered.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval SimpleGraph TauCeti.Probability

namespace TauCeti.Examples.PoissonIsolatedCount

variable {V : Type*} [Fintype V] (p : I)

/-- On one vertex the bound of `TauCeti.Probability.tvDist_isolatedCount_le`, with
`λ = 1 (1 - p)^0 = 1`, is an equality. -/
theorem tvDist_isolatedCount_of_card_eq_one (hV : Fintype.card V = 1) :
    tvDist (G(V, p).map isolatedCount) (poissonMeasure 1) =
      2 * (1 - Real.exp (-1)) * ((1 - p : ℝ) ^ (Fintype.card V - 1) +
        ((Fintype.card V : ℝ) - 1) * p * (1 - p) ^ (Fintype.card V - 2)) := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hV.le
  have hcount : (isolatedCount : SimpleGraph V → ℕ) = fun _ ↦ 1 := by
    funext G
    rw [Subsingleton.elim G ⊥, isolatedCount_bot, hV]
  simp [hcount, hV, poissonMeasure_real_singleton]

end TauCeti.Examples.PoissonIsolatedCount
