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
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import TauCeti.Algebra.Order.Ring.Cast
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.Log.ScaledExp
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TotalProgeny
import TauCeti.Probability.GaltonWatson.BorelTail
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# Large components of a sparse random graph and the survival of a branching process

Write `q(c)` for the extinction probability of a Galton–Watson process with Poisson offspring of
mean `c`, and `I_c = c - 1 - log c`. In the random graph `G(n, p_n)` with `n p_n → c > 0`, the
component of a vertex has at least `k` vertices with probability
`1 - q(c) + O(|n p_n - c| + k / n)`, uniformly in `k ≥ K log n`, for every `K` with `K I_c > 1`.
So this probability is close to the survival probability `1 - q(c)` when also `k = o(n)`. For
`c > 1` the survival probability is the positive root `ζ` of `1 - ζ = e^(-cζ)`, and the expected
number of vertices in components of at least `K log n` vertices is about `ζ n`.

The two bounds behind this hold for every graph size:

  `1 - q((|V| + 1 - k) p) ≤ P(componentSize G v ≥ k)`,
  `P(componentSize G v > t) ≤ 1 - q(m r) + q(m r) e^(-t I_{m r})`,

the second for `m ≥ |V| - 1` and `e^(-r) ≤ 1 - p`.

The component size lies between two binomial total progenies. Below, a process with binomial
offspring survives with at least the probability of one with Poisson offspring of the same mean.
Above, `Bin(m, p)` is dominated by the Poisson law of mean `c = m r`, and a Poisson process
conditioned to die out is a Poisson process with the same rate and mean `c q(c) ≤ 1`, strictly below
`1` unless `c = 1`. No comparison of the two offspring laws in total variation is needed, and the
lower bound has no error term besides the change of the mean.

## Main results

* `SimpleGraph.one_sub_extinctionProb_le_binomialRandom_real_le_componentSize`: the lower bound.
* `SimpleGraph.binomialRandom_real_lt_componentSize_le_one_sub_extinctionProb_add`: the upper bound.
* `SimpleGraph.exists_abs_binomialRandom_real_le_componentSize_sub_le`: if `n p_n → c > 0`
  and `K I_c > 1`, then `P(componentSize G v ≥ k) = 1 - q(c) + O(|n p_n - c| + k / n)` uniformly in
  `k ≥ K log n` and in the vertex `v`.
* `SimpleGraph.exists_abs_binomialRandom_real_le_componentSize_sub_le_of_one_sub_eq_exp`: for
  `p_n = c / n` with `c > 1` and `K I_c > 1` the probability is `ζ + O(k / n)`.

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
  have hZ := isGaltonWatson_coord (ν := poissonMeasure (m * r))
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

/-- The rate `-log (1 - p)` of the dominating Poisson law, read in `ℝ`. -/
private theorem coe_toNNReal_neg_log_one_sub (p : I) :
    ((-log (1 - p)).toNNReal : ℝ) = -log (1 - p) :=
  coe_toNNReal _ (neg_log_one_sub_nonneg p.property.1 p.property.2)

/-- If `n p_n → c`, then the means `-n log (1 - p_n)` of the dominating Poisson laws tend to `c`. -/
private theorem tendsto_mul_toNNReal_neg_log {c : ℝ} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n * (-log (1 - p n)).toNNReal : ℝ)) atTop (𝓝 c) := by
  have h := (tendsto_nat_mul_log_one_add_of_tendsto (g := fun n ↦ -(p n : ℝ)) (t := -c)
    (by simpa using hp.neg)).neg
  rw [neg_neg] at h
  refine h.congr fun n ↦ ?_
  rw [coe_toNNReal_neg_log_one_sub, mul_neg, ← sub_eq_add_neg]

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
  filter_upwards [(tendsto_zero_of_tendsto_mul_atTop hp).eventually_le_const one_half_pos,
    eventually_gt_atTop 0,
    hp.eventually_le_const (lt_add_one (c : ℝ)), (hI.const_mul K).eventually_const_lt hK,
    hI.eventually_const_lt hIc,
    hI.eventually_le_const (sub_lt_sub_right (sub_one_lt (c : ℝ)) (log c))]
    with n hhalf hn hnp hKI hI0 hIle k hk hKk v
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have hexpr : exp (-(r n : ℝ)) ≤ 1 - p n := by
    rw [coe_toNNReal_neg_log_one_sub, neg_neg, exp_log (by linarith)]
  have hup := binomialRandom_real_lt_componentSize_le_one_sub_extinctionProb_add hexpr v
    (m := n) (by simp) t
  -- The change of the mean from `c` to `n r_n`.
  have hlip : (poissonMeasure c).extinctionProb - (poissonMeasure (n * r n)).extinctionProb ≤
      2 * (|n * (p n : ℝ) - c| + 2 * ((c + 1) ^ 2 / n)) := by
    refine (le_abs_self _).trans ((abs_extinctionProb_poissonMeasure_sub_le c (n * r n)).trans ?_)
    rw [abs_sub_comm, NNReal.coe_mul, NNReal.coe_natCast, coe_toNNReal_neg_log_one_sub]
    gcongr
    refine (abs_mul_neg_log_one_sub_sub_le n.cast_nonneg hhalf c).trans ?_
    gcongr
    rw [show n * (p n : ℝ) ^ 2 = (n * (p n : ℝ)) ^ 2 / n by field_simp]
    have := (p n).property.1
    gcongr
  -- The finite part of the tail is at most a multiple of `1 / n`.
  have hexp := exp_neg_mul_le_exp_div (t := t) (Nat.one_le_cast.2 hn) hI0.le (le_of_lt hKI) hIle
    (by exact_mod_cast hKk)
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
    exact (Nat.abs_cast_add_one_sub_mul_sub_le hk (p n).property.1 _).trans (by linarith)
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

/-- **Large components of `G(n, c / n)`.** Let `c > 1`, let `ζ > 0` solve `1 - ζ = e^(-cζ)`, and let
`K (c - 1 - log c) > 1`. In `G(n, c / n)`, with `c / n` clipped to `[0, 1]`, the component of a
vertex has at least `k` vertices with probability `ζ + O(k / n)`, uniformly in the vertex and in
`k ≥ K log n`. -/
theorem exists_abs_binomialRandom_real_le_componentSize_sub_le_of_one_sub_eq_exp {c ζ K : ℝ}
    (hc : 1 < c) (hζ0 : 0 < ζ) (hζ : 1 - ζ = exp (-(c * ζ))) (hK : 1 < K * (c - 1 - log c)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, K * log n ≤ k → ∀ v : Fin n,
      |G(Fin n, Set.projIcc 0 1 zero_le_one (c / n)).real {G | k ≤ G.componentSize v} - ζ| ≤
        C * (k / n) := by
  lift c to ℝ≥0 using by linarith
  have hsurv := ((pos_and_one_sub_eq_exp_neg_mul_iff c).1 ⟨hζ0, hζ⟩).2
  -- For `n ≥ c` nothing is clipped, and `n p_n = c`.
  have hp : ∀ᶠ n : ℕ in atTop,
      n * (Set.projIcc (0 : ℝ) 1 zero_le_one (c / n) : ℝ) = c := by
    filter_upwards [eventually_ge_atTop ⌈c⌉₊, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hcn : (c : ℝ) ≤ n := by exact_mod_cast Nat.ceil_le.1 hn
    rw [Set.projIcc_of_mem _ ⟨by positivity, (div_le_one hn').2 hcn⟩]
    exact mul_div_cancel₀ _ hn'.ne'
  obtain ⟨C, hC⟩ := exists_abs_binomialRandom_real_le_componentSize_sub_le
    (zero_lt_one.trans (by exact_mod_cast hc)) hK
    (tendsto_const_nhds.congr' (hp.mono fun _ h ↦ h.symm))
  refine ⟨C, ?_⟩
  filter_upwards [hC, hp] with n hC hp k hk v
  simpa [hp, hsurv] using hC k hk v

end SimpleGraph
