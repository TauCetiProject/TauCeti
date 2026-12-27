/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.IsolatedCount
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LogTime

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
having none has limiting probability `e^(-1/2)`, not `e^(-2)`. At `log n / n` the probability of
none exceeds `e^(-1)` by asymptotically `e^(-1) (log n)² / (2 n)`, and the distance to the Poisson
law with mean `1` is of exact order `(log n)² / n`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory unitInterval SimpleGraph TauCeti.Probability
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

/-- At `c = 0`, no isolated vertex has limiting probability `e^(-1)`. -/
example : Tendsto (fun n : ℕ ↦ G(Fin n, RandomGraph.logTime 1 0 n).real
    {G | ∀ v, ¬ G.IsIsolated v}) atTop (𝓝 (Real.exp (-1))) := by
  simpa using tendsto_binomialRandom_real_setOf_forall_not_isIsolated
    (V := fun n ↦ Fin n) (p := fun n ↦ RandomGraph.logTime 1 0 n) (c := 0)
    (tendsto_id.congr (by simp))
    (by simpa using RandomGraph.tendsto_natCast_mul_logTime_sub_mul_log one_pos 0)

/-- At `c = 0`, exactly one isolated vertex has limiting probability `e^(-1)`. -/
example : Tendsto (fun n : ℕ ↦ G(Fin n, RandomGraph.logTime 1 0 n).real
    {G | G.isolatedCount = 1}) atTop (𝓝 (Real.exp (-1))) := by
  simpa using tendsto_binomialRandom_real_setOf_isolatedCount_eq
    (V := fun n ↦ Fin n) (p := fun n ↦ RandomGraph.logTime 1 0 n) (c := 0)
    (tendsto_id.congr (by simp))
    (by simpa using RandomGraph.tendsto_natCast_mul_logTime_sub_mul_log one_pos 0) 1

/-- At `c = log 2`, no isolated vertex has limiting probability `e^(-1/2)`. -/
example : Tendsto (fun n : ℕ ↦ G(Fin n, RandomGraph.logTime 1 (Real.log 2) n).real
    {G | ∀ v, ¬ G.IsIsolated v}) atTop (𝓝 (Real.exp (-(1 / 2)))) := by
  have h := tendsto_binomialRandom_real_setOf_forall_not_isIsolated
    (V := fun n ↦ Fin n) (p := fun n ↦ RandomGraph.logTime 1 (Real.log 2) n) (c := Real.log 2)
    (tendsto_id.congr (by simp))
    (by simpa using RandomGraph.tendsto_natCast_mul_logTime_sub_mul_log one_pos (Real.log 2))
  rwa [Real.exp_neg (Real.log 2), Real.exp_log two_pos, ← one_div] at h

/-- At `p = log n / n`, the probability of no isolated vertex exceeds its limit `e^(-1)` by
asymptotically `e^(-1) (log n)² / (2 n)`. -/
example : (fun n : ℕ ↦ G(Fin n, RandomGraph.logTime 1 0 n).real
    {G | ∀ v, ¬ G.IsIsolated v} - Real.exp (-1)) ~[atTop]
      fun n : ℕ ↦ Real.exp (-1) * (Real.log n ^ 2 / (2 * n)) := by
  simpa using isEquivalent_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_exp_neg
    (V := fun n ↦ Fin n) (p := fun n ↦ RandomGraph.logTime 1 0 n) (c := 0)
    (tendsto_id.congr (by simp))
    (by simpa using RandomGraph.eventually_natCast_mul_logTime one_pos 0)

/-- At `p = log n / n`, the distance between the law of the number of isolated vertices and the
Poisson law with mean `1` is of exact order `(log n)² / n`. -/
example : (fun n : ℕ ↦ tvDist (G(Fin n, RandomGraph.logTime 1 0 n).map isolatedCount)
    (poissonMeasure 1)) =Θ[atTop] fun n : ℕ ↦ Real.log n ^ 2 / n := by
  simpa using isTheta_tvDist_isolatedCount_of_eq_exp_neg
    (V := fun n ↦ Fin n) (p := fun n ↦ RandomGraph.logTime 1 0 n) (c := 0) (lam := 1) (by simp)
    (tendsto_id.congr (by simp))
    (by simpa using RandomGraph.eventually_natCast_mul_logTime one_pos 0)

end TauCeti.Examples.PoissonIsolatedCount
