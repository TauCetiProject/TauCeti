/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.MaxComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ComponentSize
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.RandomWalk.SubcriticalExploration

/-!
# The largest component of a subcritical binomial random graph

Let `n = |V|` and `n p ≤ l ≤ 1`, or more generally `m p ≤ l ≤ 1` for some `m ≥ n - 1`, and let
`I_l = l - 1 - log l`, the Cramér rate of the Poisson law of mean `l` at `1`. The walk exploring the
component of a vertex `v` of `G(V, p)` is dominated by the walk with independent `Bin(m, p)` steps,
whose exponential tail gives

  `P(componentSize G v > t) ≤ e^(-t I_l)`

for every `t` (for `l = 0` this is the trivial bound `e^t`, as `log 0 = 0`), and a union bound over
the vertices gives

  `P(maxComponentSize G > t) ≤ n e^(-t I_l)`.

For `0 < l < 1` the rate `I_l` is positive, so for `a > 1 / I_l` the second bound at `t = a log n`
is of order `n ^ (1 - a I_l)`: with probability tending to `1`, the largest component has at most
`a log n` vertices. For `G(n, c/n)` with `0 < c < 1` the constant `1 / I_c` is the sharp one.

## Main results

* `SimpleGraph.binomialRandom_real_lt_componentSize_le_exp_neg`: the exponential tail of the size
  of the component of a vertex.
* `SimpleGraph.binomialRandom_real_lt_maxComponentSize_le`: the exponential tail of the size of the
  largest component.
* `SimpleGraph.tendsto_binomialRandom_real_lt_maxComponentSize_div_log`: for edge probabilities
  `p_n` with `n p_n ≤ c < 1` eventually, and `a > 1 / I_c`, the probability that the largest
  component has more than `a log n` vertices tends to `0`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorem 4.4 and (4.3.10)–(4.3.12).
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press (2007), Theorem 2.3.1.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Topology unitInterval TauCeti.Probability

namespace SimpleGraph

variable {V : Type*} [Fintype V] {p : I} {m : ℕ} {l : ℝ}

/-- **Exponential tail of a subcritical component.** If `m ≥ |V| - 1` and `m p ≤ l ≤ 1`, for
instance with `m = |V|`, then the component of a vertex of `G(V, p)` has more than `t` vertices with
probability at most `e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem binomialRandom_real_lt_componentSize_le_exp_neg (hm : Fintype.card V - 1 ≤ m)
    (hl1 : l ≤ 1) (hmp : m * (p : ℝ) ≤ l) (v : V) (t : ℕ) :
    G(V, p).real {G | t < G.componentSize v} ≤ exp (-(t * (l - 1 - log l))) :=
  (ENNReal.toReal_mono (measure_ne_top _ _)
    (binomialRandom_le_componentSize_le_infinitePi_binomial p v hm (t + 1))).trans
    (infinitePi_binomial_real_forall_lt_one_add_sum_le_exp_neg hl1 hmp t)

/-- **Exponential tail of the largest subcritical component.** If `m ≥ |V| - 1` and `m p ≤ l ≤ 1`,
for instance with `m = |V|`, then the largest component of `G(V, p)` has more than `t` vertices with
probability at most `|V| e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem binomialRandom_real_lt_maxComponentSize_le (hm : Fintype.card V - 1 ≤ m) (hl1 : l ≤ 1)
    (hmp : m * (p : ℝ) ≤ l) (t : ℕ) :
    G(V, p).real {G | t < G.maxComponentSize} ≤
      Fintype.card V * exp (-(t * (l - 1 - log l))) := by
  simp_rw [lt_maxComponentSize_iff, Set.ofPred_exists]
  exact G(V, p).measureReal_iUnion_fintype_le_card_mul fun v ↦
    binomialRandom_real_lt_componentSize_le_exp_neg hm hl1 hmp v t

/-- **The largest subcritical component is at most logarithmic.** Let `0 < c < 1` and let the edge
probabilities `p n` satisfy `n * p n ≤ c` for large `n`. For every `a > 1 / I_c`, where
`I_c = c - 1 - log c`, the probability that the largest component of `G(n, p n)` has more than
`a log n` vertices tends to `0`. -/
theorem tendsto_binomialRandom_real_lt_maxComponentSize_div_log {c a : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (ha : 1 / (c - 1 - log c) < a) {p : ℕ → I}
    (hp : ∀ᶠ n : ℕ in atTop, n * (p n : ℝ) ≤ c) :
    Tendsto (fun n : ℕ ↦ G(Fin n, p n).real {G | a < G.maxComponentSize / log n}) atTop (𝓝 0) := by
  have hI : 0 < c - 1 - log c := sub_pos.2 (log_lt_sub_one_of_pos hc0 hc1.ne)
  set r := c - 1 - log c
  have hr : 0 < a * r - 1 := sub_pos.2 ((div_lt_iff₀ hI).1 ha)
  have ha0 : 0 < a := (one_div_pos.2 hI).trans ha
  -- The bound at `t = ⌊a log n⌋` is at most `e^{I_c} n ^ (1 - a I_c)`.
  have hlim : Tendsto (fun n : ℕ ↦ exp r * (n : ℝ) ^ (-(a * r - 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul (exp r)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [hp, eventually_gt_atTop 1] with n hpn hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : 0 < log n := log_pos (Nat.one_lt_cast.2 hn)
  calc G(Fin n, p n).real {G | a < G.maxComponentSize / log n}
      ≤ G(Fin n, p n).real {G | ⌊a * log n⌋₊ < G.maxComponentSize} := by
        refine measureReal_mono fun G hG ↦ ?_
        exact (Nat.floor_lt (by positivity)).2 ((lt_div_iff₀ hlog).1 hG)
    _ ≤ n * exp (-(⌊a * log n⌋₊ * r)) := by
        simpa using binomialRandom_real_lt_maxComponentSize_le (V := Fin n) (m := n)
          (by simp) hc1.le hpn ⌊a * log n⌋₊
    _ ≤ n * exp (-((a * log n - 1) * r)) := by
        gcongr
        exact (Nat.sub_one_lt_floor _).le
    _ = exp r * (n : ℝ) ^ (-(a * r - 1)) := by
        rw [rpow_def_of_pos hn0]
        nth_rw 1 [← exp_log hn0]
        rw [← exp_add, ← exp_add]
        ring_nf

end SimpleGraph
