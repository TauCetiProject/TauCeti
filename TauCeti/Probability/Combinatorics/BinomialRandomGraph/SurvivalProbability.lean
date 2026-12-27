/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import TauCeti.Probability.GaltonWatson.Extinction
public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TotalProgeny
import TauCeti.Probability.Distributions.Binomial.StochasticOrder
import TauCeti.Probability.GaltonWatson.BorelTail
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# Large components of a sparse random graph and the survival of a branching process

In the random graph `G(n, p)` with `n p` close to `c`, the component of a vertex has at least
`k` vertices, for `k` of logarithmic order or larger, with nearly the probability `1 - q` that a
Galton–Watson process with Poisson offspring of mean `c` survives. For `c > 1` this is the positive
root `ζ` of `1 - ζ = e^(-cζ)`, so the expected number of vertices in components of at least
`K log n` vertices is about `ζ n`.

The two bounds behind this hold for every graph size. Write `q(c)` for the extinction probability of
Poisson offspring of mean `c`, and `I_c = c - 1 - log c`. Then

  `1 - q((|V| + 1 - k) p) ≤ P(componentSize G v ≥ k)`,
  `P(componentSize G v > t) ≤ 1 - q(m r) + q(m r) e^(-t I_{m r})`,

the second for `m ≥ |V| - 1` and `e^(-r) ≤ 1 - p`.

The component size lies between two binomial total progenies. Below, a process with binomial
offspring survives with at least the probability of one with Poisson offspring of the same mean.
Above, `Bin(m, p)` is dominated by the Poisson law of mean `m r`, and a Poisson process that dies
out is a subcritical Poisson process with the same rate. No comparison of the two offspring laws in
total variation is needed, and the lower bound has no error term besides the change of the mean.

## Main results

* `SimpleGraph.one_sub_extinctionProb_le_binomialRandom_real_le_componentSize`: the lower bound.
* `SimpleGraph.binomialRandom_real_lt_componentSize_le_one_sub_extinctionProb_add`: the upper bound.
* `SimpleGraph.exists_abs_binomialRandom_real_le_componentSize_sub_le`: if `n p_n → c` and
  `K I_c > 1`, then `P(componentSize G v ≥ k) = 1 - q(c) + O(|n p_n - c| + k / n)` uniformly in
  `k ≥ K log n` and in the vertex `v`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Proposition 4.9.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory Real TauCeti.Probability unitInterval
open scoped NNReal Topology

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **Lower bound by a survival probability.** For every vertex `v` and every `k`, the component of
`v` in `G(V, p)` has at least `k` vertices with at least the probability that a Galton–Watson
process with Poisson offspring of mean `(|V| + 1 - k) p` survives. The subtraction is truncated: for
`k > |V|` the mean is `0` and the bound is trivial. -/
theorem one_sub_extinctionProb_le_binomialRandom_real_le_componentSize (p : I) (v : V) (k : ℕ) :
    1 - (poissonMeasure ((Fintype.card V + 1 - k : ℕ) * unitInterval.toNNReal p)).extinctionProb ≤
      G(V, p).real {G | k ≤ G.componentSize v} := by
  set m := Fintype.card V + 1 - k
  set P := markovChainLaw (dirac 1) (gwKernel Bin(m, p))
  have hmeas : MeasurableSet {x : ℕ → ℕ | ∃ n, x n = 0} := by measurability
  -- A path that never reaches `0` has infinite total progeny.
  have hsub : {x : ℕ → ℕ | ∃ n, x n = 0}ᶜ ⊆ {x | (k : ℕ∞) ≤ totalProgeny x} := fun x hx ↦ by
    have htop : totalProgeny x = ⊤ := totalProgeny_eq_top_iff.2 <| by
      rw [Function.support_eq_univ fun n hn ↦ hx ⟨n, hn⟩]
      exact Set.infinite_univ
    simp [htop]
  calc _ ≤ 1 - Bin(m, p).extinctionProb :=
        sub_le_sub_left (extinctionProb_binomial_le_extinctionProb_poissonMeasure m p) 1
    _ = P.real {x | ∃ n, x n = 0}ᶜ := by
        rw [probReal_compl_eq_one_sub hmeas, extinctionProb_def]
    _ ≤ P.real {x | (k : ℕ∞) ≤ totalProgeny x} := measureReal_mono hsub
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _)
        (le_binomialRandom_le_componentSize p v le_rfl)

/-- **Upper bound by a survival probability.** Let `e^(-r) ≤ 1 - p`, let `m ≥ |V| - 1`, and let `q`
be the extinction probability of a Galton–Watson process with Poisson offspring of mean `c = m r`.
The component of a vertex `v` in `G(V, p)` has more than `t` vertices with probability at most
`1 - q + q e^(-t I)`, where `I = c - 1 - log c`. -/
theorem binomialRandom_real_lt_componentSize_le_one_sub_extinctionProb_add {p : I} {r : ℝ≥0}
    (hr : exp (-r) ≤ 1 - p) (v : V) {m : ℕ} (hm : Fintype.card V - 1 ≤ m) (t : ℕ) :
    G(V, p).real {G | t < G.componentSize v} ≤
      1 - (poissonMeasure (m * r)).extinctionProb +
        (poissonMeasure (m * r)).extinctionProb * exp (-(t * (m * r - 1 - log (m * r)))) := by
  have hZ : IsGaltonWatson (poissonMeasure (m * r)) (fun n (x : ℕ → ℕ) ↦ x n)
      (markovChainLaw (dirac 1) (gwKernel (poissonMeasure (m * r)))) :=
    isGaltonWatson_iff.2 HasLaw.id
  have hle := (binomialRandom_le_componentSize_le p v hm (t + 1)).trans
    (markovChainLaw_gwKernel_le_totalProgeny_mono (stochasticLE_binomial_poissonMeasure m hr) 1
      (t + 1))
  refine (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans ?_
  have h := hZ.measureReal_lt_totalProgeny_le_of_poissonMeasure t
  simp_rw [← ENat.add_one_le_iff (ENat.natCast_ne_top t)] at h
  exact_mod_cast h

/-- The extinction probability of Poisson offspring is `2`-Lipschitz in the mean, in real form. -/
private theorem abs_extinctionProb_poissonMeasure_sub_le (c d : ℝ≥0) :
    |(poissonMeasure c).extinctionProb - (poissonMeasure d).extinctionProb| ≤ 2 * |(c : ℝ) - d| :=
  mod_cast lipschitzWith_extinctionProb_poissonMeasure.dist_le_mul c d

/-- Replacing the mean `n p` by the mean `-n log (1 - p)` of the dominating Poisson law changes the
distance to `c` by at most `2 n p²`. -/
private theorem abs_mul_toNNReal_neg_log_sub_le (n : ℕ) (c : ℝ) {p : I} (hp : (p : ℝ) ≤ 1 / 2) :
    |n * ((-log (1 - p)).toNNReal : ℝ) - c| ≤ |n * (p : ℝ) - c| + 2 * (n * (p : ℝ) ^ 2) := by
  rw [coe_toNNReal _ (neg_log_one_sub_nonneg p.property.1 p.property.2)]
  have h1 := neg_log_one_sub_le_add_two_mul_sq hp
  have h2 := neg_log_one_sub_sub_nonneg (x := p) (by linarith)
  have hn := n.cast_nonneg (α := ℝ)
  refine (abs_sub_le _ (n * (p : ℝ)) _).trans ?_
  rw [add_comm, ← mul_sub, abs_of_nonneg (mul_nonneg hn h2)]
  linarith [mul_le_mul_of_nonneg_left h1 hn]

/-- If `n p_n` converges, then `p_n ≤ 1 / 2` for large `n`. -/
private theorem eventually_le_one_half {c : ℝ} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2 := by
  have h0 := hp.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h0.eventually_le_const (u := 1 / 2) (by norm_num), eventually_ne_atTop 0]
    with n h hn
  rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)] at h

/-- If `n p_n → c`, then the means `-n log (1 - p_n)` of the dominating Poisson laws tend to `c`. -/
private theorem tendsto_mul_toNNReal_neg_log {c : ℝ} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n * (-log (1 - p n)).toNNReal : ℝ)) atTop (𝓝 c) := by
  have hsmall : Tendsto (fun n : ℕ ↦ |n * (p n : ℝ) - c| + 2 * (n * (p n : ℝ) ^ 2)) atTop
      (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) ^ 2) atTop (𝓝 0) := by
      refine ((hp.pow 2).div_atTop tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      field_simp
    simpa using ((hp.sub_const c).abs).add (hsq.const_mul 2)
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_le_one_half hp).mono fun n hn ↦ abs_mul_toNNReal_neg_log_sub_le n c hn) hsmall)

/-- With a rate `J` such that `K J ≥ 1`, the exponential `e^(-t J)` is `O(1 / n)` as soon as
`t + 1 ≥ K log n`. -/
private theorem exp_neg_mul_le_div {n t : ℕ} (hn : 0 < n) {J K L : ℝ} (hJ : 0 ≤ J)
    (hKJ : 1 ≤ K * J) (hJL : J ≤ L) (ht : K * log n ≤ (t + 1 : ℕ)) :
    exp (-(t * J)) ≤ exp L / n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog : log n ≤ (t + 1) * J := by
    push_cast at ht
    nlinarith [log_natCast_nonneg n, mul_le_mul_of_nonneg_right ht hJ]
  calc exp (-(t * J)) ≤ exp (L - log n) := exp_le_exp.2 (by linarith)
    _ = exp L / n := by rw [exp_sub, exp_log hn0]

/-- The mean `(n + 1 - k) p` in the lower bound is within `k p` of `n p`, for `k ≥ 1`. -/
private theorem abs_natCast_sub_mul_sub_le {n k : ℕ} (hk : 1 ≤ k) (c : ℝ) (p : I) :
    |((n + 1 - k : ℕ) : ℝ) * p - c| ≤ |n * (p : ℝ) - c| + k * p := by
  have h1 : ((n + 1 - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n + 1 - k ≤ n)
  have h2 : (n : ℝ) ≤ (n + 1 - k : ℕ) + k := by exact_mod_cast (by omega : n ≤ n + 1 - k + k)
  refine (abs_sub_le _ (n * (p : ℝ)) _).trans ?_
  rw [add_comm, ← sub_mul,
    abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) p.property.1)]
  gcongr
  nlinarith [p.property.1]

/-- **The upper bound at a sequence of edge probabilities.** If `n p_n → c > 0` and `K I_c > 1`,
then `P(componentSize G v ≥ k) ≤ 1 - q(c) + O(|n p_n - c| + k / n)` uniformly in `k ≥ K log n`. -/
private theorem exists_binomialRandom_real_le_componentSize_sub_le {c : ℝ≥0} (hc : 0 < c) {K : ℝ}
    (hK : 1 < K * (c - 1 - log c)) {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → K * log n ≤ k → ∀ v : Fin n,
      G(Fin n, p n).real {G | k ≤ G.componentSize v} - (1 - (poissonMeasure c).extinctionProb) ≤
        2 * |n * (p n : ℝ) - c| + C * (k / n) := by
  set r : ℕ → ℝ≥0 := fun n ↦ (-log (1 - p n)).toNNReal
  have hr := tendsto_mul_toNNReal_neg_log hp
  have hI : Tendsto (fun n : ℕ ↦ (n * r n : ℝ) - 1 - log (n * r n)) atTop (𝓝 (c - 1 - log c)) :=
    (hr.sub_const 1).sub (hr.log (by exact_mod_cast hc.ne'))
  have hIc : 0 < (c : ℝ) - 1 - log c := by
    have := log_le_sub_one_of_pos (NNReal.coe_pos.2 hc)
    exact (sub_nonneg.2 this).lt_of_ne fun h ↦ by simp [← h] at hK; linarith
  refine ⟨4 * (c + 1) ^ 2 + exp (c - log c), ?_⟩
  filter_upwards [eventually_le_one_half hp, eventually_gt_atTop 0,
    hp.eventually_le_const (lt_add_one (c : ℝ)), (hI.const_mul K).eventually_const_lt hK,
    hI.eventually_const_lt hIc,
    hI.eventually_le_const (sub_lt_sub_right (sub_one_lt (c : ℝ)) (log c))]
    with n hhalf hn hnp hKI hI0 hIle k hk hKk v
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have hexpr : exp (-(r n : ℝ)) ≤ 1 - p n := by
    rw [coe_toNNReal _ (neg_log_one_sub_nonneg (p n).property.1 (p n).property.2), neg_neg,
      exp_log (by linarith)]
  have hup := binomialRandom_real_lt_componentSize_le_one_sub_extinctionProb_add hexpr v
    (m := n) (by simp) t
  -- The change of the mean from `c` to `n r_n`.
  have hlip : (poissonMeasure c).extinctionProb - (poissonMeasure (n * r n)).extinctionProb ≤
      2 * (|n * (p n : ℝ) - c| + 2 * ((c + 1) ^ 2 / n)) := by
    refine (le_abs_self _).trans ((abs_extinctionProb_poissonMeasure_sub_le c (n * r n)).trans ?_)
    push_cast
    rw [abs_sub_comm]
    gcongr
    refine (abs_mul_toNNReal_neg_log_sub_le n c hhalf).trans ?_
    gcongr
    rw [show n * (p n : ℝ) ^ 2 = (n * (p n : ℝ)) ^ 2 / n by field_simp]
    have := (p n).property.1
    gcongr
  -- The finite part of the tail is at most a multiple of `1 / n`.
  have hexp := exp_neg_mul_le_div hn hI0.le (le_of_lt hKI) hIle hKk
  have hq1 := extinctionProb_le_one (ν := poissonMeasure (n * r n))
  have hmul := mul_le_of_le_one_left (exp_pos (-(t * (n * r n - 1 - log (n * r n))))).le hq1
  have hk1 : 1 / (n : ℝ) ≤ (t + 1 : ℕ) / n := by gcongr; exact_mod_cast hk
  have hC : (4 * (c + 1) ^ 2 + exp (c - log c)) * (1 / n) ≤
      (4 * (c + 1) ^ 2 + exp (c - log c)) * ((t + 1 : ℕ) / n) := by gcongr
  calc _ ≤ 2 * (|n * (p n : ℝ) - c| + 2 * ((c + 1) ^ 2 / n)) + exp (c - log c) / n := by
        simp only [Nat.succ_le_iff]
        linarith
    _ = 2 * |n * (p n : ℝ) - c| + (4 * (c + 1) ^ 2 + exp (c - log c)) * (1 / n) := by ring
    _ ≤ _ := by gcongr

/-- **Large components are as likely as survival.** Let `n p_n → c > 0` and let
`K (c - 1 - log c) > 1`. In `G(n, p_n)` the component of a vertex has at least `k` vertices with
probability `1 - q + O(|n p_n - c| + k / n)`, uniformly in the vertex and in `k ≥ K log n`, where
`1 - q` is the survival probability of a Galton–Watson process with Poisson offspring of mean `c`.
The condition on `K` excludes `c = 1`. -/
theorem exists_abs_binomialRandom_real_le_componentSize_sub_le {c : ℝ≥0} (hc : 0 < c) {K : ℝ}
    (hK : 1 < K * (c - 1 - log c)) {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, K * log n ≤ k → ∀ v : Fin n,
      |G(Fin n, p n).real {G | k ≤ G.componentSize v} - (1 - (poissonMeasure c).extinctionProb)| ≤
        C * (|n * (p n : ℝ) - c| + k / n) := by
  have hK0 : 0 < K := by
    have := log_le_sub_one_of_pos (NNReal.coe_pos.2 hc)
    by_contra! hK0
    linarith [mul_nonpos_of_nonpos_of_nonneg hK0 (sub_nonneg.2 this)]
  obtain ⟨C, hC⟩ := exists_binomialRandom_real_le_componentSize_sub_le hc hK hp
  refine ⟨max 2 (max C (2 * (c + 1))), ?_⟩
  filter_upwards [hC, eventually_gt_atTop 1, hp.eventually_le_const (lt_add_one (c : ℝ))]
    with n hC hn hnp k hKk v
  have hk : 1 ≤ k := by
    have : (0 : ℝ) < k := (mul_pos hK0 (log_pos (by exact_mod_cast hn))).trans_le hKk
    exact_mod_cast this
  set q := (poissonMeasure c).extinctionProb
  have hlow := one_sub_extinctionProb_le_binomialRandom_real_le_componentSize (p n) v k
  rw [Fintype.card_fin] at hlow
  have hkp : k * (p n : ℝ) ≤ (c + 1) * (k / n) := by
    calc k * (p n : ℝ) = n * (p n : ℝ) * (k / n) := by field_simp
      _ ≤ _ := by gcongr
  have hlip : (poissonMeasure ((n + 1 - k : ℕ) * unitInterval.toNNReal (p n))).extinctionProb - q ≤
      2 * (|n * (p n : ℝ) - c| + (c + 1) * (k / n)) := by
    refine (le_abs_self _).trans ((abs_extinctionProb_poissonMeasure_sub_le _ c).trans ?_)
    rw [NNReal.coe_mul, NNReal.coe_natCast, unitInterval.coe_toNNReal]
    gcongr
    exact (abs_natCast_sub_mul_sub_le hk c (p n)).trans (by linarith)
  have ha := abs_nonneg (n * (p n : ℝ) - c)
  have hb : (0 : ℝ) ≤ k / n := by positivity
  have h2 := mul_le_mul_of_nonneg_right (le_max_left 2 (max C (2 * (c + 1)))) ha
  have h3 := mul_le_mul_of_nonneg_right
    ((le_max_left C (2 * (c + 1))).trans (le_max_right 2 _)) hb
  have h4 := mul_le_mul_of_nonneg_right
    ((le_max_right C (2 * (c + 1))).trans (le_max_right 2 _)) hb
  rw [abs_le, mul_add]
  constructor
  · linarith
  · linarith [hC k hk hKk v]

end SimpleGraph
