/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.MaxComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.EdgeProb
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LogarithmicComponents
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.SecondMoment
import TauCeti.Probability.RandomWalk.SubcriticalExploration

/-!
# The largest component of a subcritical binomial random graph

Let `n = |V|` and `m p ≤ l ≤ 1` for some `m ≥ n - 1`, for instance `m = n`, and let
`I_l = l - 1 - log l`, the Cramér rate of the Poisson law of mean `l` at `1`. The walk exploring the
component of a vertex `v` of `G(V, p)` is dominated by the walk with independent `Bin(m, p)` steps,
whose exponential tail gives

  `P(componentSize G v > t) ≤ e^(-t I_l)`

for every `t` (for `l = 0` this is the trivial bound `e^t`, as `log 0 = 0`), and a union bound over
the vertices gives

  `P(maxComponentSize G > t) ≤ n e^(-t I_l)`.

For `0 < l < 1` the rate `I_l` is positive, so for `a > 1 / I_l` the second bound at `t = a log n`
is of order `n ^ (1 - a I_l)`: with probability tending to `1`, the largest component has at most
`a log n` vertices.

The constant is sharp. If `n p_n → c` with `0 < c < 1`, then for `a < 1 / I_c` components with at
least `a log n` vertices are expected in `G(n, p_n)`, and by the second moment method they exist
with probability tending to `1`. This lower bound only needs `n p_n ≥ c` for large `n`, for any
`c > 0`, as adding edges can only enlarge the largest component. The size of the largest component
divided by `log n` therefore converges in probability to `1 / I_c`. Both errors are powers of `n`: a
deviation by more than `ε` has probability `O(n ^ (-δ))` for every `δ < ε I_c`.

## Main results

* `SimpleGraph.binomialRandom_real_lt_componentSize_le_exp_neg`: the exponential tail of the size
  of the component of a vertex.
* `SimpleGraph.binomialRandom_real_lt_maxComponentSize_le`: the exponential tail of the size of the
  largest component.
* `SimpleGraph.isBigO_binomialRandom_real_lt_maxComponentSize_div_log` and
  `SimpleGraph.isBigO_binomialRandom_real_maxComponentSize_div_log_lt`: polynomial bounds for the
  probabilities that the largest component has more, or fewer, than `a log n` vertices.
* `SimpleGraph.tendsto_binomialRandom_real_lt_maxComponentSize_div_log`: for edge probabilities
  `p_n` with `(n - 1) p_n ≤ c` eventually, where `0 < c < 1`, and for `a > 1 / I_c`, the probability
  that the largest component has more than `a log n` vertices tends to `0`.
* `SimpleGraph.isBigO_binomialRandom_real_lt_abs_maxComponentSize_div_log_sub`: the deviation of the
  size of the largest component, divided by `log n`, from `1 / I_c`.
* `SimpleGraph.tendsto_maxComponentSize_div_log`: its convergence in probability for `G(n, c/n)`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorems 4.4 and 4.5, (4.3.10)–(4.3.12) and §4.3.3.
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press (2007), Theorem 2.3.1.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real Topology unitInterval
open TauCeti.Probability

namespace SimpleGraph

variable {V : Type*} [Fintype V] {p : I} {l : ℝ}

/-- **Exponential tail of a subcritical component.** If `m ≥ |V| - 1` and `m p ≤ l ≤ 1`, then the
component of a vertex of `G(V, p)` has more than `t` vertices with probability at most
`e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem binomialRandom_real_lt_componentSize_le_exp_neg {m : ℕ} (hm : Fintype.card V - 1 ≤ m)
    (hl1 : l ≤ 1) (hmp : m * (p : ℝ) ≤ l) (v : V) (t : ℕ) :
    G(V, p).real {G | t < G.componentSize v} ≤ exp (-(t * (l - 1 - log l))) :=
  (ENNReal.toReal_mono (measure_ne_top _ _)
    (binomialRandom_le_componentSize_le_infinitePi_binomial p v hm (t + 1))).trans
    (infinitePi_binomial_real_forall_lt_one_add_sum_le_exp_neg hl1 hmp t)

/-- **Exponential tail of the largest subcritical component.** If `m ≥ |V| - 1` and `m p ≤ l ≤ 1`,
then the largest component of `G(V, p)` has more than `t` vertices with probability at most
`|V| e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem binomialRandom_real_lt_maxComponentSize_le {m : ℕ} (hm : Fintype.card V - 1 ≤ m)
    (hl1 : l ≤ 1) (hmp : m * (p : ℝ) ≤ l) (t : ℕ) :
    G(V, p).real {G | t < G.maxComponentSize} ≤
      Fintype.card V * exp (-(t * (l - 1 - log l))) := by
  simp_rw [lt_maxComponentSize_iff, Set.ofPred_exists]
  exact G(V, p).measureReal_iUnion_fintype_le_card_mul fun v ↦
    binomialRandom_real_lt_componentSize_le_exp_neg hm hl1 hmp v t

/-- **Upper tail of the largest subcritical component on the logarithmic scale.** Let `0 < c ≤ 1`
and `I_c = c - 1 - log c`, and let the edge probabilities `p n` satisfy `(n - 1) * p n ≤ c` for
large `n`. For every real `a`, the largest component of `G(n, p n)` has more than `a log n` vertices
with probability `O(n ^ (1 - a I_c))`. -/
theorem isBigO_binomialRandom_real_lt_maxComponentSize_div_log {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (a : ℝ) {p : ℕ → I} (hp : ∀ᶠ n : ℕ in atTop, (n - 1 : ℕ) * (p n : ℝ) ≤ c) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | a < G.maxComponentSize / log n}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 - a * (c - 1 - log c)) := by
  have hI : 0 ≤ c - 1 - log c := sub_nonneg.2 (log_le_sub_one_of_pos hc0)
  set r := c - 1 - log c
  refine .of_bound (exp r) ?_
  filter_upwards [hp, eventually_gt_atTop 1] with n hpn hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : 0 < log n := log_pos (Nat.one_lt_cast.2 hn)
  have : Nonempty (Fin n) := ⟨0, by omega⟩
  rw [norm_of_nonneg measureReal_nonneg, norm_of_nonneg (by positivity)]
  -- Apply the exponential tail at `t = ⌊a log n⌋`.
  calc G(Fin n, p n).real {G | a < G.maxComponentSize / log n}
      ≤ G(Fin n, p n).real {G | ⌊a * log n⌋₊ < G.maxComponentSize} := by
        refine measureReal_mono fun G hG ↦ ?_
        exact (Nat.floor_lt' ((maxComponentSize_pos_iff G).2 this).ne').2 ((lt_div_iff₀ hlog).1 hG)
    _ ≤ n * exp (-(⌊a * log n⌋₊ * r)) := by
        simpa using binomialRandom_real_lt_maxComponentSize_le (V := Fin n) (m := n - 1)
          (by simp) hc1 hpn ⌊a * log n⌋₊
    _ ≤ n * exp (-((a * log n - 1) * r)) := by
        gcongr
        exact (Nat.sub_one_lt_floor _).le
    _ = exp r * (n : ℝ) ^ (1 - a * r) := by
        rw [rpow_def_of_pos hn0]
        nth_rw 1 [← exp_log hn0]
        rw [← exp_add, ← exp_add]
        ring_nf

/-- **The largest subcritical component is at most logarithmic.** Let `0 < c < 1` and let the edge
probabilities `p n` satisfy `(n - 1) * p n ≤ c` for large `n`. For every `a > 1 / I_c`, where
`I_c = c - 1 - log c`, the probability that the largest component of `G(n, p n)` has more than
`a log n` vertices tends to `0`. -/
theorem tendsto_binomialRandom_real_lt_maxComponentSize_div_log {c a : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (ha : 1 / (c - 1 - log c) < a) {p : ℕ → I}
    (hp : ∀ᶠ n : ℕ in atTop, (n - 1 : ℕ) * (p n : ℝ) ≤ c) :
    Tendsto (fun n : ℕ ↦ G(Fin n, p n).real {G | a < G.maxComponentSize / log n}) atTop (𝓝 0) := by
  have hI : 0 < c - 1 - log c := sub_pos.2 (log_lt_sub_one_of_pos hc0 hc1.ne)
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.2 ((div_lt_iff₀ hI).1 ha))).comp
    tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, neg_sub] at hlim
  exact (isBigO_binomialRandom_real_lt_maxComponentSize_div_log hc0 hc1.le a hp).trans_tendsto hlim

section Limit

variable {a c δ : ℝ} {p : ℕ → I}

/-- Let `c > 0`. If `δ < x + y I_c`, where `I_c = c - 1 - log c`, then `δ < x + y I_d` for all `d`
near `c`. -/
private lemma eventually_lt_add_mul_rate (hc0 : 0 < c) {x y : ℝ}
    (h : δ < x + y * (c - 1 - log c)) : ∀ᶠ d in 𝓝 c, δ < x + y * (d - 1 - log d) := by
  have hcont : ContinuousAt (fun d ↦ x + y * (d - 1 - log d)) c := by
    fun_prop (disch := exact hc0.ne')
  exact hcont.eventually_const_lt h

/-- If `n * p n → c`, then the expected degree `(n - 1) * p n` is eventually at most `d`, for every
`d > c`. -/
private lemma eventually_natCast_sub_one_mul_le {d : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (hcd : c < d) :
    ∀ᶠ n : ℕ in atTop, (n - 1 : ℕ) * (p n : ℝ) ≤ d := by
  filter_upwards [hp.eventually_le_const hcd] with n hn
  refine (mul_le_mul_of_nonneg_right ?_ (p n).property.1).trans hn
  exact_mod_cast Nat.sub_le n 1

/-- The lower tail of the largest component when `n * p n → c` with `0 < c < 1`, from the second
moment method. -/
private lemma isBigO_maxComponentSize_div_log_lt_of_tendsto (ha : 0 < a) (hc0 : 0 < c) (hc1 : c < 1)
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (hδ : δ < 1 - a * (c - 1 - log c)) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | G.maxComponentSize / log n < a}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Choose `b > a I_c` with `2 b < 1 + a I_c - δ`, then `a' > a` with `a' I_c < b`, and `d > c`.
  obtain ⟨b, hab, hb⟩ := exists_between
    (show a * (c - 1 - log c) < (1 + a * (c - 1 - log c) - δ) / 2 by linarith)
  obtain ⟨a', haa', ha'b⟩ :=
    ((continuous_mul_const (c - 1 - log c)).continuousAt.eventually_lt_const hab).exists_gt
  obtain ⟨d, hcd, hd1, hd⟩ := ((eventually_lt_nhds hc1).and (eventually_lt_add_mul_rate
    (x := 1 - 2 * b) (y := a) hc0 (by linarith : δ < _))).exists_gt
  have key := isBigO_binomialRandom_real_setOf_forall_componentSize_lt (a := a) (b := b) (δ := δ)
    (p := p) (k := fun n ↦ ⌈a * log n⌉₊) (hc0.trans hcd) hd1 ?_ (.of_forall fun n ↦ Nat.le_ceil _)
    ?_ (by linarith)
  · refine IsBigO.trans (.of_norm_eventuallyLE ?_) key
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    rw [norm_of_nonneg measureReal_nonneg]
    refine measureReal_mono fun G hG w ↦ Nat.lt_ceil.2 (lt_of_le_of_lt ?_ ((div_lt_iff₀ hn).1 hG))
    exact_mod_cast G.componentSize_le_maxComponentSize w
  · exact eventually_natCast_sub_one_mul_le hp hcd
  · filter_upwards [eventually_rpow_neg_le_binomialRandom_real_le_componentSize hc0 hp ha'b,
      (hlog.const_mul_atTop (sub_pos.2 haa')).eventually_ge_atTop 1, hlog.eventually_ge_atTop 0,
      eventually_gt_atTop 0] with n hn h1 hn0 hpos
    refine ⟨⟨0, hpos⟩, hn _ ?_ _⟩
    linarith [Nat.ceil_lt_add_one (mul_nonneg ha.le hn0)]

/-- **Lower tail of the largest component on the logarithmic scale.** Let `c > 0` and
`I_c = c - 1 - log c`, and let the edge probabilities `p n` satisfy `c ≤ n * p n` for large `n`. For
every real `a` and every `δ < 1 - a I_c`, the largest component of `G(n, p n)` has fewer than
`a log n` vertices with probability `O(n ^ (-δ))`. -/
theorem isBigO_binomialRandom_real_maxComponentSize_div_log_lt (hc0 : 0 < c)
    (hp : ∀ᶠ n : ℕ in atTop, c ≤ n * (p n : ℝ)) (hδ : δ < 1 - a * (c - 1 - log c)) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | G.maxComponentSize / log n < a}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  rcases le_or_gt a 0 with ha | ha
  · -- The event is empty.
    have (n : ℕ) (G : SimpleGraph (Fin n)) : ¬ G.maxComponentSize / log n < a :=
      not_lt.2 (ha.trans (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg n)))
    simpa [this] using isBigO_zero _ _
  -- Choose `d < 1` with `0 < d < c` and `δ < 1 - a I_d`, near `c` if `c ≤ 1` and near `1` if not.
  have hmin : δ < 1 + -a * (min c 1 - 1 - log (min c 1)) := by
    rcases le_total c 1 with hc | hc
    · rw [min_eq_left hc]
      linarith
    · rw [min_eq_right hc, log_one]
      linarith [mul_nonneg ha.le (sub_nonneg.2 (log_le_sub_one_of_pos hc0))]
  have hm0 : 0 < min c 1 := lt_min hc0 one_pos
  obtain ⟨d, hdm, hd0, hd⟩ :=
    ((eventually_gt_nhds hm0).and (eventually_lt_add_mul_rate hm0 hmin)).exists_lt
  obtain ⟨hdc, hd1⟩ := lt_min_iff.1 hdm
  -- Compare `G(n, p n)` with `G(n, d / n)`, whose edge probability is smaller.
  refine IsBigO.trans (.of_norm_eventuallyLE ?_) (isBigO_maxComponentSize_div_log_lt_of_tendsto ha
    hd0 hd1 (TauCeti.RandomGraph.tendsto_natCast_mul_edgeProb hd0.le) (by linarith))
  filter_upwards [hp, eventually_gt_atTop 0] with n hn hpos
  rw [norm_of_nonneg measureReal_nonneg]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ((stochasticLE_binomialRandom
    ?_).measure_le_of_isLowerSet (by simp) .of_discrete fun G H hHG hG ↦ ?_)
  · exact Subtype.coe_le_coe.1 (le_of_mul_le_mul_left
      ((TauCeti.RandomGraph.natCast_mul_edgeProb_le hd0.le n).trans (hdc.le.trans hn))
      (Nat.cast_pos.2 hpos))
  · refine lt_of_le_of_lt ?_ (Set.mem_ofPred.1 hG)
    gcongr
    exact maxComponentSize_mono hHG

/-- **The largest subcritical component, with a rate.** Let `n * p n → c` with `0 < c < 1`, and let
`I_c = c - 1 - log c`. For every real `ε` and every `δ < ε I_c`, the size of the largest component
of `G(n, p n)` divided by `log n` differs from `1 / I_c` by more than `ε` with probability
`O(n ^ (-δ))`. -/
theorem isBigO_binomialRandom_real_lt_abs_maxComponentSize_div_log_sub {ε : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (hδ : δ < ε * (c - 1 - log c)) :
    (fun n : ℕ ↦ G(Fin n, p n).real
      {G | ε < |G.maxComponentSize / log n - 1 / (c - 1 - log c)|}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  have hI : 0 < c - 1 - log c := sub_pos.2 (log_lt_sub_one_of_pos hc0 hc1.ne)
  have hrate : 1 / (c - 1 - log c) * (c - 1 - log c) = 1 := one_div_mul_cancel hI.ne'
  -- Apply the lower tail at some `b < c` and the upper tail at some `d > c`, both close to `c`.
  obtain ⟨b, hbc, hb0, hb⟩ := ((eventually_gt_nhds hc0).and (eventually_lt_add_mul_rate (δ := δ)
    (x := 1) (y := -(1 / (c - 1 - log c) - ε)) hc0 (by linarith))).exists_lt
  have hlower := isBigO_binomialRandom_real_maxComponentSize_div_log_lt (δ := δ)
    (a := 1 / (c - 1 - log c) - ε) hb0 (hp.eventually_const_le hbc) (by linarith)
  obtain ⟨d, hcd, hd1, hd⟩ := ((eventually_lt_nhds hc1).and (eventually_lt_add_mul_rate (δ := δ)
    (x := -1) (y := 1 / (c - 1 - log c) + ε) hc0 (by linarith))).exists_gt
  have hupper := isBigO_binomialRandom_real_lt_maxComponentSize_div_log (hc0.trans hcd) hd1.le
    (1 / (c - 1 - log c) + ε) (eventually_natCast_sub_one_mul_le hp hcd)
  have hpow := (TauCeti.isBigO_rpow_rpow_atTop_of_le
    (by linarith : 1 - (1 / (c - 1 - log c) + ε) * (d - 1 - log d) ≤ -δ)).comp_tendsto
    tendsto_natCast_atTop_atTop
  refine IsBigO.trans (.of_norm_le fun n ↦ ?_) ((hupper.trans hpow).add hlower)
  rw [norm_of_nonneg measureReal_nonneg]
  refine (measureReal_mono fun G hG ↦ ?_).trans (measureReal_union_le _ _)
  rcases lt_abs.1 (Set.mem_ofPred.1 hG) with h | h
  · exact .inl (lt_sub_iff_add_lt'.1 h)
  · exact .inr (Set.mem_ofPred.2 (by linarith))

/-- **The largest component of `G(n, c / n)` for `0 < c < 1`.** The size of the largest component
divided by `log n` converges in probability to `1 / I_c`, where `I_c = c - 1 - log c`. The edge
probability is `TauCeti.RandomGraph.edgeProb c n`, which is `c / n` clipped to `[0, 1]`. -/
theorem tendsto_maxComponentSize_div_log (hc0 : 0 < c) (hc1 : c < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ G(Fin n, TauCeti.RandomGraph.edgeProb c n).real
      {G | ε < |G.maxComponentSize / log n - 1 / (c - 1 - log c)|}) atTop (𝓝 0) := by
  have hI : 0 < c - 1 - log c := sub_pos.2 (log_lt_sub_one_of_pos hc0 hc1.ne)
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (mul_pos hε hI)
  exact (isBigO_binomialRandom_real_lt_abs_maxComponentSize_div_log_sub hc0 hc1
    (TauCeti.RandomGraph.tendsto_natCast_mul_edgeProb hc0.le) hδ).trans_tendsto
    ((tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop)

end Limit

end SimpleGraph
