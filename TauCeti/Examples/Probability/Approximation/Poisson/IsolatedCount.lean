/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.IsolatedCount
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Poisson approximation of the isolated-vertex count: one vertex, and the threshold

The graph on one vertex has exactly one isolated vertex, whatever `p` is. The mean of the count is
`1`, and the bound of `TauCeti.Probability.tvDist_isolatedCount_le` is `2 (1 - e^(-1))`, the exact
total variation distance between the point mass at `1` and the Poisson law with mean `1`. So the
factor `2` in that bound cannot be lowered.

At the threshold for connectivity, the limits of
`TauCeti.Probability.tendsto_binomialRandom_real_setOf_isolatedCount_eq` at the edge probabilities
`log n / n` and `(log n + log 2) / n` check the sign of the constant `c`: at `c = 0` having no
isolated vertex and having exactly one both have limiting probability `e^(-1)`, and at `c = log 2`
having none has limiting probability `e^(-1/2)`, not `e^(-2)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval SimpleGraph TauCeti.Probability
open scoped Topology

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

/-- At the edge probability `(log n + c) / n`, the hypothesis `n p - log n → c` of the limit
theorems holds. -/
private theorem tendsto_card_mul_logTime_sub_log (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (Fintype.card (Fin n) : ℝ) * RandomGraph.logTime 1 c n -
      Real.log (Fintype.card (Fin n))) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [RandomGraph.eventually_natCast_mul_logTime one_pos c] with n hn
  simp [hn]

/-- At `c = 0`, no isolated vertex has limiting probability `e^(-1)`. -/
example : Tendsto (fun n : ℕ ↦ G(Fin n, RandomGraph.logTime 1 0 n).real
    {G | ∀ v, ¬ G.IsIsolated v}) atTop (𝓝 (Real.exp (-1))) := by
  simpa using tendsto_binomialRandom_real_setOf_forall_not_isIsolated
    (tendsto_id.congr (by simp)) (tendsto_card_mul_logTime_sub_log 0)

/-- At `c = 0`, exactly one isolated vertex has limiting probability `e^(-1)`. -/
example : Tendsto (fun n : ℕ ↦ G(Fin n, RandomGraph.logTime 1 0 n).real
    {G | G.isolatedCount = 1}) atTop (𝓝 (Real.exp (-1))) := by
  simpa using tendsto_binomialRandom_real_setOf_isolatedCount_eq
    (tendsto_id.congr (by simp)) (tendsto_card_mul_logTime_sub_log 0) 1

/-- At `c = log 2`, no isolated vertex has limiting probability `e^(-1/2)`. -/
example : Tendsto (fun n : ℕ ↦ G(Fin n, RandomGraph.logTime 1 (Real.log 2) n).real
    {G | ∀ v, ¬ G.IsIsolated v}) atTop (𝓝 (Real.exp (-(1 / 2)))) := by
  have h := tendsto_binomialRandom_real_setOf_forall_not_isIsolated
    (tendsto_id.congr (by simp)) (tendsto_card_mul_logTime_sub_log (Real.log 2))
  rwa [Real.exp_neg (Real.log 2), Real.exp_log two_pos, ← one_div] at h

end TauCeti.Examples.PoissonIsolatedCount
