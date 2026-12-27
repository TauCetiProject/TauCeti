/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.TriangleCount
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique

/-!
# The Poisson approximation of the triangle count is attained on three vertices

On three vertices the triangle count of `G(V, p)` is a single Bernoulli variable with mean
`q = p³`. The bound of `TauCeti.Probability.tvDist_triangleCount_le` is then `2 (1 - e^(-q)) q`,
which is the exact total variation distance from the Poisson law with mean `q`. So the factor `2`
in that bound cannot be lowered.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset SimpleGraph TauCeti.Probability

namespace TauCeti.Examples.PoissonTriangleCount

variable {V : Type*} [Fintype V] (p : I)

/-- On three vertices the triangle count of `G(V, p)` is a Bernoulli variable with success
probability `p³`. -/
theorem map_triangleCount_of_card_eq_three (hV : Fintype.card V = 3) :
    G(V, p).map triangleCount = bernoulliMeasure (1 : ℕ) 0 (p ^ 3) := by
  have hcount : (triangleCount : SimpleGraph V → ℕ) =
      {G | G.IsClique ((univ : Finset V) : Set V)}.indicator 1 := by
    funext G
    have h := G.triangleCount_eq_sum_indicator (R := ℕ)
    rwa [Nat.cast_id, ← hV, ← card_univ, powersetCard_self, sum_singleton] at h
  rw [hcount, (hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := G(V, p))
    (MeasurableSet.of_discrete).nullMeasurableSet).map_eq]
  congr 1
  exact Subtype.ext ((binomialRandom_real_setOf_isClique p univ).trans (by simp [hV]))

/-- On three vertices the bound of `TauCeti.Probability.tvDist_triangleCount_le`, with
`λ = C(3, 3) p³ = p³`, is an equality. -/
theorem tvDist_triangleCount_of_card_eq_three (hV : Fintype.card V = 3) :
    tvDist (G(V, p).map triangleCount) (poissonMeasure (unitInterval.toNNReal (p ^ 3))) =
      2 * (1 - Real.exp (-(unitInterval.toNNReal (p ^ 3) : ℝ))) *
        ((p : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * (p : ℝ) ^ 2 * (1 - p)) := by
  rw [map_triangleCount_of_card_eq_three p hV, tvDist_bernoulliMeasure_poissonMeasure, hV]
  simp only [unitInterval.coe_toNNReal, Set.Icc.coe_pow, Nat.cast_ofNat, sub_self]
  ring

end TauCeti.Examples.PoissonTriangleCount
