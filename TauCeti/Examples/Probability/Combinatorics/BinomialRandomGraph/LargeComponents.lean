/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LargeComponents
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ReachableCount
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# Checks for the large components of a random graph

* The theorem that at most one component is large, for the edge probabilities `c / n` clipped to
  `[0, 1]` and three quarters of the size `ζ n` of the giant component.
* The theorem that at most one component is larger than logarithmic, at `c = 2` and with a
  prescribed exponent.
* At criticality no component has linear size.
* The binomial bound on the number of reachable vertices, evaluated on two vertices.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real unitInterval
open scoped NNReal Topology

namespace SimpleGraph

/-- For `c > 1` there is `ζ > 0` with `1 - ζ = e^(-c ζ)` such that `G(n, c / n)` has two different
components with at least `(3 / 4) ζ n` vertices each with probability `O(1 / n)`. -/
example {c : ℝ≥0} (hc : 1 < c) :
    ∃ ζ : ℝ, 0 < ζ ∧ 1 - ζ = exp (-(c * ζ)) ∧
      (fun n : ℕ ↦ G(Fin n, TauCeti.RandomGraph.edgeProb c n).real
        {G | ∃ v w, ¬ G.Reachable v w ∧ 3 / 4 * ζ * n ≤ G.componentSize v ∧
          3 / 4 * ζ * n ≤ G.componentSize w}) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
  obtain ⟨ζ, ⟨hζ0, hζ⟩, -⟩ := TauCeti.Probability.existsUnique_pos_one_sub_eq_exp_neg_mul hc
  exact ⟨ζ, hζ0, hζ, isBigO_binomialRandom_real_not_reachable_and_le_componentSize_rpow
    (TauCeti.RandomGraph.tendsto_natCast_mul_edgeProb c.coe_nonneg) hζ0 hζ (by linarith) 1⟩

/-- In `G(n, 2 / n)` the exponent of the bound can be prescribed: for some `K > 0` there are two
different components with at least `K log n` vertices each with probability `O(n^(-10))`. -/
example : ∃ K : ℝ, 0 < K ∧ (fun n : ℕ ↦ G(Fin n, TauCeti.RandomGraph.edgeProb 2 n).real
    {G | ∃ v w, ¬ G.Reachable v w ∧ K * log n ≤ G.componentSize v ∧
      K * log n ≤ G.componentSize w}) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-10 : ℝ) :=
  exists_isBigO_binomialRandom_real_not_reachable_and_mul_log_le_componentSize one_lt_two
    (TauCeti.RandomGraph.tendsto_natCast_mul_edgeProb zero_le_two) 10

/-- At criticality, `n p_n → 1`, the probability that `G(n, p_n)` has a component with at least
`x n` vertices is exponentially small, for every `x > 0`. -/
example {p : ℕ → I} (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 1)) {x : ℝ} (hx : 0 < x) :
    ∃ r > 0, (fun n : ℕ ↦ G(Fin n, p n).real {G | ∃ v, x * n ≤ G.componentSize v}) =O[atTop]
      fun n : ℕ ↦ exp (-(r * n)) :=
  isBigO_binomialRandom_real_le_componentSize hp hx (by
    rw [one_mul]
    linarith [add_one_lt_exp (neg_ne_zero.2 hx.ne')])

/-- On two vertices, the binomial bound on the probability that only `v` itself is reachable from
`v` is `P(Bin(1, p) = 0) = 1 - p`, the probability that the only possible edge is absent. -/
example (p : I) (v : Fin 2) :
    G(Fin 2, p).real {G | {x | ∃ a ∈ ({v} : Finset (Fin 2)), G.Reachable a x}.ncard = 1} ≤
      1 - p := by
  simpa using binomialRandom_real_ncard_reachable_eq_le p {v} 1

end SimpleGraph
