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
# Poisson approximation of the triangle count: three vertices, and the threshold

On three vertices the triangle count of `G(V, p)` is a single Bernoulli variable with mean
`q = p³`. The bound of `TauCeti.Probability.tvDist_triangleCount_le` is then `2 (1 - e^(-q)) q`,
which is the exact total variation distance from the Poisson law with mean `q`. So the factor `2`
in that bound cannot be lowered.

At the edge probability `1 / (n + 1)`, where `n p → 1`, the number of triangles of `G(n, p)` is
asymptotically Poisson with mean `1 / 6`: the probabilities of no triangle and of exactly one
triangle tend to `e^(-1/6)` and `e^(-1/6) / 6`.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval Finset SimpleGraph TauCeti.Probability
open scoped Topology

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

/-- The edge probability `1 / (n + 1)`. -/
noncomputable def edgeProbability (n : ℕ) : I :=
  ⟨1 / ((n : ℝ) + 1), unitInterval.div_mem zero_le_one (by positivity) (by simp)⟩

/-- The value of `edgeProbability n` is `1 / (n + 1)`. -/
@[simp]
theorem coe_edgeProbability (n : ℕ) : (edgeProbability n : ℝ) = 1 / ((n : ℝ) + 1) := (rfl)

/-- The edge probability `1 / (n + 1)` is at the threshold: `n / (n + 1)` tends to `1`. -/
private theorem tendsto_card_mul_edgeProbability :
    Tendsto (fun n : ℕ ↦ (Fintype.card (Fin n) : ℝ) * edgeProbability n) atTop (𝓝 1) := by
  simpa [div_eq_mul_inv] using tendsto_natCast_div_add_atTop (1 : ℝ)

/-- With edge probability `1 / (n + 1)`, the probability that `G(n, p)` has no triangle tends to
`e^(-1/6)`. -/
theorem tendsto_cliqueFree_three_edgeProbability :
    Tendsto (fun n : ℕ ↦ G(Fin n, edgeProbability n).real {G | G.CliqueFree 3}) atTop
      (𝓝 (Real.exp (-(1 / 6)))) := by
  simpa using tendsto_binomialRandom_real_setOf_cliqueFree_three
    (tendsto_id.congr (by simp)) tendsto_card_mul_edgeProbability

/-- With edge probability `1 / (n + 1)`, the probability that `G(n, p)` has exactly one triangle
tends to `e^(-1/6) / 6`. -/
theorem tendsto_triangleCount_eq_one_edgeProbability :
    Tendsto (fun n : ℕ ↦ G(Fin n, edgeProbability n).real {G | G.triangleCount = 1}) atTop
      (𝓝 (Real.exp (-(1 / 6)) / 6)) := by
  simpa [div_eq_mul_inv] using tendsto_binomialRandom_real_setOf_triangleCount_eq
    (tendsto_id.congr (by simp)) tendsto_card_mul_edgeProbability 1

end TauCeti.Examples.PoissonTriangleCount
