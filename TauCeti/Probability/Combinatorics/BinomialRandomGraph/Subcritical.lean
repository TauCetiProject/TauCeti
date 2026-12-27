/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ComponentSize
public import TauCeti.Probability.RandomWalk.SubcriticalExploration
import TauCeti.MeasureTheory.Measure.Real

/-!
# The largest component of a subcritical binomial random graph

Let `l ≤ 1` and let `G` be the binomial random graph `G(V, p)` on `n` vertices with `n p ≤ l`, or
more generally `m p ≤ l` for some `m ≥ n - 1`. Then, for every `t`,

  `P(maxComponentSize G > t) ≤ n e^(-t I_l)`,  where  `I_l = l - 1 - log l`

is the Cramér rate of the Poisson law of mean `l` at `1`. The component of a single vertex has
more than `t` vertices with probability at most `e^(-t I_l)`: it is dominated by the exploration
walk of independent `Bin(m, p)` variables
(`SimpleGraph.binomialRandom_le_componentSize_le_infinitePi_binomial`), whose exponential tail is
`TauCeti.Probability.infinitePi_binomial_real_forall_lt_one_add_sum_le_exp_neg`. The union bound
over the `n` vertices gives the bound on the largest component.

For `0 < c < 1` and edge probabilities `p n` with `n p n ≤ c`, so in particular for `p n = c / n`,
this gives the upper half of the logarithmic law of the largest subcritical component: for every
`ε > 0`, the probability that the largest component of `G(n, p n)` has more than
`(1 / I_c + ε) log n` vertices is at most `e^(I_c) n^(-ε I_c)`, which tends to `0`.

## Main results

* `SimpleGraph.binomialRandom_lt_componentSize_le`: the component of a vertex of `G(V, p)` has
  more than `t` vertices with probability at most `e^(-t I_l)`.
* `SimpleGraph.binomialRandom_lt_maxComponentSize_le`: the largest component of `G(V, p)` has more
  than `t` vertices with probability at most `n e^(-t I_l)`.
* `SimpleGraph.tendsto_binomialRandom_lt_maxComponentSize_div_log`: for `0 < c < 1`, the
  probability that the largest component of `G(n, p n)` has more than `(1 / I_c + ε) log n`
  vertices tends to `0`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press,
  2017, (4.3.10)–(4.3.12) and Theorem 4.4.
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press, 2007, proof of Theorem 2.3.1.
-/

public section

open Filter Finset MeasureTheory Measure ProbabilityTheory Real Topology unitInterval
  TauCeti.Probability

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **The component of a vertex of a subcritical binomial random graph.** If `m ≥ |V| - 1` and
`m p ≤ l ≤ 1`, then for every vertex `v` and every `t` the component of `v` in `G(V, p)` has more
than `t` vertices with probability at most `e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem binomialRandom_lt_componentSize_le (p : I) (v : V) {m : ℕ}
    (hm : Fintype.card V - 1 ≤ m) {l : ℝ} (hl1 : l ≤ 1) (hmp : m * (p : ℝ) ≤ l) (t : ℕ) :
    G(V, p).real {G | t < G.componentSize v} ≤ exp (-(t * (l - 1 - log l))) := by
  have h := binomialRandom_le_componentSize_le_infinitePi_binomial p v hm (t + 1)
  simp_rw [Nat.add_one_le_iff] at h
  refine le_trans ?_ (infinitePi_binomial_real_forall_lt_one_add_sum_le_exp_neg hl1 hmp t)
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

/-- **The largest component of a subcritical binomial random graph.** If `m ≥ |V| - 1` and
`m p ≤ l ≤ 1`, then for every `t` the largest component of `G(V, p)` has more than `t` vertices
with probability at most `|V| e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem binomialRandom_lt_maxComponentSize_le (p : I) {m : ℕ} (hm : Fintype.card V - 1 ≤ m)
    {l : ℝ} (hl1 : l ≤ 1) (hmp : m * (p : ℝ) ≤ l) (t : ℕ) :
    G(V, p).real {G | t < G.maxComponentSize} ≤
      Fintype.card V * exp (-(t * (l - 1 - log l))) := by
  have hunion : {G : SimpleGraph V | t < G.maxComponentSize} =
      ⋃ v, {G : SimpleGraph V | t < G.componentSize v} := by
    ext G
    simp
  rw [hunion]
  exact G(V, p).measureReal_iUnion_fintype_le_card_mul fun v ↦
    binomialRandom_lt_componentSize_le p v hm hl1 hmp t

/-- **The upper half of the logarithmic law of the largest subcritical component.** Let
`0 < c < 1` and let `p n` be edge probabilities with `n p n ≤ c`, for instance `p n = c / n`.
Then for every `ε > 0` the probability that the largest component of `G(n, p n)` has more than
`(1 / I_c + ε) log n` vertices tends to `0`, where `I_c = c - 1 - log c`. -/
theorem tendsto_binomialRandom_lt_maxComponentSize_div_log {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {p : ℕ → I} (hp : ∀ n, n * (p n : ℝ) ≤ c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ G(Fin n, p n).real
        {G | 1 / (c - 1 - log c) + ε < (G.maxComponentSize : ℝ) / log n})
      atTop (𝓝 0) := by
  set r := c - 1 - log c
  have hr0 : 0 < r := by linarith [log_lt_sub_one_of_pos hc0 hc1.ne]
  set a := 1 / r + ε with ha
  have ha0 : 0 < a := add_pos (one_div_pos.2 hr0) hε
  -- The bound `e^r n^(-ε r)`, written through `log n`, tends to `0`.
  have hlim : Tendsto (fun n : ℕ ↦ exp r * exp (-(ε * r) * log n)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ -(ε * r) * log n) atTop atBot :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
        (neg_neg_of_pos (mul_pos hε hr0))
    simpa using (tendsto_exp_atBot.comp hlog).const_mul (exp r)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn)
  set t := ⌊a * log n⌋₊
  -- A largest component with more than `a log n` vertices has more than `⌊a log n⌋` vertices.
  have hsub : {G : SimpleGraph (Fin n) | a < (G.maxComponentSize : ℝ) / log n} ⊆
      {G | t < G.maxComponentSize} := by
    intro G hG
    rw [Set.mem_ofPred_eq, lt_div_iff₀ hlog] at hG
    exact Nat.cast_lt.1 ((Nat.floor_le (mul_pos ha0 hlog).le).trans_lt hG)
  refine (measureReal_mono hsub).trans ?_
  refine (binomialRandom_lt_maxComponentSize_le (p n) (m := n) (by simp) hc1.le (hp n) t).trans ?_
  -- Since `t > a log n - 1`, the bound `n e^(-t r)` is at most `e^r e^((1 - a r) log n)`.
  have ht : a * log n - 1 < t := by linarith [Nat.lt_floor_add_one (a * log n)]
  have har : 1 - a * r = -(ε * r) := by
    rw [ha, add_mul, one_div_mul_cancel hr0.ne']
    ring
  calc (Fintype.card (Fin n) : ℝ) * exp (-(t * r)) = exp (log n + -(t * r)) := by
        rw [exp_add, exp_log (by positivity), Fintype.card_fin]
    _ ≤ exp (r + -(ε * r) * log n) :=
        exp_le_exp.2 (by rw [← har]; nlinarith [mul_lt_mul_of_pos_right ht hr0])
    _ = exp r * exp (-(ε * r) * log n) := exp_add _ _

end SimpleGraph
