/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.IsolatedCount
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LogTime
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Checks for the Poisson approximation of the isolated-vertex count

The bound of `TauCeti.Probability.tvDist_isolatedCount_le` is compared with the exact total
variation distance in three cases.

* The graph on one vertex has exactly one isolated vertex, whatever `p` is. The mean of the count
  is `1`, and the bound is `2 (1 - e^(-1))`, the exact distance between the point mass at `1` and
  the Poisson law with mean `1`. So the factor `2` in the bound cannot be lowered.
* On two vertices the count is `2` when the edge is absent and `0` otherwise. For `p = 1/2` the
  mean is `1`, the distance is `2 - 3 e^(-1)`, and the bound is `2 (1 - e^(-1))`.
* For `p = 1` and at least two vertices the graph is complete, so there is no isolated vertex. The
  mean, the distance and the bound are all `0`.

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

/-- On two vertices the number of isolated vertices of `G(V, p)` is `2` with probability `1 - p`,
when the edge is absent, and `0` otherwise. -/
theorem map_isolatedCount_of_card_eq_two (hV : Fintype.card V = 2) :
    G(V, p).map isolatedCount = bernoulliMeasure (2 : ℕ) 0 (σ p) := by
  classical
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hV)
  have hmem (v : V) : v = a ∨ v = b := by simpa [huniv] using Finset.mem_univ v
  -- a vertex is isolated exactly when the only possible edge is absent
  have hiso (G : SimpleGraph V) : G.IsIsolated b ↔ G.IsIsolated a := by
    have ha : G.IsIsolated a ↔ ¬ G.Adj a b :=
      ⟨fun h ↦ h b, fun h w ↦ by rcases hmem w with rfl | rfl <;> simp [h]⟩
    have hb : G.IsIsolated b ↔ ¬ G.Adj a b :=
      ⟨fun h h' ↦ h a h'.symm, fun h w ↦ by
        rcases hmem w with rfl | rfl
        · exact fun h' ↦ h h'.symm
        · exact G.irrefl⟩
    rw [ha, hb]
  have hcount : (isolatedCount : SimpleGraph V → ℕ) =
      {G | G.IsIsolated a}.indicator fun _ ↦ 2 := by
    funext G
    have h := G.isolatedCount_eq_sum_indicator (R := ℕ)
    rw [Nat.cast_id, huniv, Finset.sum_pair hab] at h
    rw [h]
    by_cases hG : G.IsIsolated a <;> simp [hG, hiso]
  rw [hcount, (hasLaw_indicator_bernoulliMeasure (P := G(V, p)) (2 : ℕ)
    (MeasurableSet.of_discrete).nullMeasurableSet).map_eq]
  congr 1
  exact Subtype.ext ((binomialRandom_real_setOf_isIsolated p a).trans (by simp [hV]))

/-- **Two vertices, `p = 1/2`.** The number of isolated vertices is `0` or `2` with probability
`1/2` each, and its law is at distance exactly `2 - 3 e^(-1)` from the Poisson law with its
mean `1`. -/
theorem tvDist_isolatedCount_of_card_eq_two_of_coe_eq_half (hV : Fintype.card V = 2)
    (hp : (p : ℝ) = 1 / 2) :
    tvDist (G(V, p).map isolatedCount) (poissonMeasure 1) = 2 - 3 * Real.exp (-1) := by
  have he := Real.exp_pos (-1)
  have he' := Real.exp_neg_one_lt_half
  rw [map_isolatedCount_of_card_eq_two p hV,
    tvDist_eq_measureReal_univ_add_sub_two_mul_tsum_min,
    tsum_eq_sum (s := {0, 2}) fun k hk ↦ ?_]
  · rw [Finset.sum_pair (by norm_num), bernoulliMeasure_real_apply_singleton_right _ two_ne_zero,
      bernoulliMeasure_real_apply_singleton_left _ two_ne_zero]
    simp only [probReal_univ, poissonMeasure_real_singleton, coe_symm_eq, hp, NNReal.coe_one]
    norm_num [Nat.factorial]
    rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  · have h0 : (bernoulliMeasure (2 : ℕ) 0 (σ p)).real {k} = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact bernoulliMeasure_real_apply_of_notMem_of_notMem _ (.singleton k)
        (by simpa using Ne.symm hk.2) (by simpa using Ne.symm hk.1)
    rw [h0, min_eq_left measureReal_nonneg]

/-- **Complete graphs.** For `p = 1` and at least two vertices, there is no isolated vertex and
the mean of the count is `0`, so its law is the Poisson law with this mean. -/
theorem map_isolatedCount_one [Nontrivial V] :
    G(V, 1).map isolatedCount = poissonMeasure 0 := by
  simp [Measure.map_dirac, poissonMeasure_zero]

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
