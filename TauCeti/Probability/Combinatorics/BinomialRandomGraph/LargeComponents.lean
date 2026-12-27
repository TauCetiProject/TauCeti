/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.EdgeProb
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Complex.Log.OneAddPow
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ReachableCount
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Supercritical
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# A supercritical random graph has at most one large component

Let `n p_n → c`, and let `x > 0` satisfy `1 - e^(-c x) < x`. We show that in the binomial random
graph `G(n, p_n)`, for every fixed number `a`, no `a` vertices have `x n` or more vertices reachable
from them, up to an event of exponentially small probability. For one vertex this says that no
component has `x n` vertices or more. For two vertices in different components, the vertices
reachable from them are those of both components, so two components with `x n` vertices each make
`2 x n` vertices reachable from two vertices, which is unlikely when `1 - e^(-2 c x) < 2 x`.

For `c ≤ 1` the condition holds for every `x > 0`. For `c > 1` it holds for every `x > ζ`, where
`ζ > 0` is the root of `1 - ζ = e^(-c ζ)`, the survival probability of a Galton–Watson process with
Poisson offspring of mean `c` (`TauCeti.Probability.one_sub_exp_neg_mul_lt`). The giant component
then has about `ζ n` vertices (van der Hofstad, Theorem 4.8), so no component is larger than that,
and no two different components have `x n` vertices or more each, for `x > ζ / 2`.

This excludes a second large component without a second moment. For `c > 1` the component sizes also
have a gap: no component has between `K log n` and `α n` vertices, for `α < ζ`
(`SimpleGraph.exists_isBigO_binomialRandom_real_exists_componentSize_mem_Icc`). With
`ζ / 2 < α < ζ`, the two results together show that at most one component has `K log n` vertices or
more.

## Main results

* `SimpleGraph.isBigO_binomialRandom_real_le_ncard_reachable`: a fixed number of vertices reaches
  `x n` vertices with exponentially small probability;
  `SimpleGraph.isBigO_binomialRandom_real_le_componentSize` is the case of one vertex.
* `SimpleGraph.isBigO_binomialRandom_real_not_reachable_and_le_componentSize`: two different
  components have `x n` vertices or more each with exponentially small probability.
* `SimpleGraph.isBigO_binomialRandom_real_not_reachable_and_le_componentSize_rpow`: for `x > ζ / 2`
  this probability is smaller than any given power of `1 / n`.
* `SimpleGraph.exists_isBigO_binomialRandom_real_not_reachable_and_mul_log_le_componentSize`: for
  `c > 1` and every `δ` there is `K` such that two different components have `K log n` vertices or
  more each with probability `O(n^(-δ))`;
  `SimpleGraph.exists_isBigO_two_large_components` is the case of the edge probabilities `c / n`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorem 4.8, Corollary 4.13 and Lemma 4.14.
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press (2007), Theorem 2.3.2.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
  TauCeti.RandomGraph unitInterval
open scoped NNReal Topology

namespace SimpleGraph

variable {c ζ x : ℝ} {p : ℕ → I}

/-- The difference of the two sides of the hypothesis of
`binomialRandom_real_le_ncard_reachable_le` at the size `⌊x n⌋`, divided by `n`, tends to
`1 - e^(-c x) - x l`. -/
private theorem tendsto_mean_sub_div (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c))
    (hx : 0 < x) (a : ℕ) (l : ℝ) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) - a) * (1 - (1 - (p n : ℝ)) ^ ⌊x * n⌋₊) -
      ((⌊x * n⌋₊ : ℝ) - a) * l) / n) atTop (𝓝 (1 - exp (-(c * x)) - x * l)) := by
  have ha : Tendsto (fun n : ℕ ↦ (a : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hfloor := (tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ ↦ (1 + -(p n : ℝ)) ^ ⌊x * n⌋₊) atTop (𝓝 (exp (-(c * x)))) := by
    refine tendsto_one_add_pow_exp_of_tendsto_mul (tendsto_nat_floor_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hx)) ?_
    rw [mul_comm c]
    refine (hfloor.mul hp).neg.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only [Function.comp_apply]
    field_simp
  simp only [← sub_eq_add_neg] at hpow
  have h := ((ha.const_sub 1).mul (hpow.const_sub 1)).sub ((hfloor.sub ha).mul_const l)
  simp only [sub_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [Function.comp_apply]
  field_simp

/-- **Few vertices do not reach too many.** Let `n p_n → c`, and let `x > 0` with
`1 - e^(-c x) < x`. There is a rate `r > 0` such that, for every `a`, the probability that at least
`x n` vertices of `G(n, p_n)` are reachable from some set of `a` vertices is `O(e^(-r n))`. -/
theorem isBigO_binomialRandom_real_le_ncard_reachable
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c)) (hx0 : 0 < x)
    (hx : 1 - exp (-(c * x)) < x) :
    ∃ r > 0, ∀ a : ℕ, (fun n : ℕ ↦ G(Fin n, p n).real {G | ∃ A : Finset (Fin n), #A = a ∧
      x * n ≤ {y | ∃ u ∈ A, G.Reachable u y}.ncard}) =O[atTop] fun n : ℕ ↦ exp (-(r * n)) := by
  obtain ⟨l, hl, hl1⟩ : ∃ l, max 0 ((1 - exp (-(c * x))) / x) < l ∧ l < 1 :=
    exists_between (max_lt one_pos ((div_lt_one hx0).2 hx))
  obtain ⟨hl0, hl⟩ := max_lt_iff.1 hl
  rw [div_lt_iff₀ hx0, mul_comm l] at hl
  set r := l - 1 - log l
  have hr : 0 < r := sub_pos.2 (log_lt_sub_one_of_pos hl0 hl1.ne)
  have hr' : 0 < 1 - exp (-r) := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hr))
  refine ⟨x * r / 2, by positivity, fun a ↦ ?_⟩
  -- The union bound over the sets of `a` vertices costs a factor `n ^ a`; half the rate absorbs it.
  have hdecay : (fun n : ℕ ↦ (n : ℝ) ^ a * exp (-(x * r * n))) =O[atTop]
      fun n : ℕ ↦ exp (-(x * r / 2 * n)) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop a
      (by positivity : 0 < x * r / 2)).isBigO.comp_tendsto tendsto_natCast_atTop_atTop
    refine (h.mul (isBigO_refl (fun n : ℕ ↦ exp (-(x * r * n))) atTop)).congr_right fun n ↦ ?_
    rw [Function.comp_apply, ← exp_add]
    ring_nf
  refine IsBigO.trans (.of_bound (exp ((a + 1) * r) / (1 - exp (-r))) ?_) hdecay
  filter_upwards [(tendsto_mean_sub_div hp hx0 a l).eventually_lt_const (sub_neg.2 hl),
    eventually_gt_atTop 0] with n hn hn0
  rw [div_lt_iff₀ (Nat.cast_pos.2 hn0), zero_mul, sub_neg] at hn
  have hset : {G : SimpleGraph (Fin n) | ∃ A : Finset (Fin n), #A = a ∧
      x * n ≤ {y | ∃ u ∈ A, G.Reachable u y}.ncard} ⊆ ⋃ A ∈ powersetCard a univ,
        {G | ⌊x * n⌋₊ ≤ {y | ∃ u ∈ A, G.Reachable u y}.ncard} := by
    rintro G ⟨A, hA, h⟩
    simp only [Set.mem_iUnion, mem_powersetCard_univ]
    exact ⟨A, hA, Nat.floor_le_of_le h⟩
  rw [norm_of_nonneg measureReal_nonneg, norm_of_nonneg (by positivity)]
  calc _ ≤ ∑ A ∈ powersetCard a (univ : Finset (Fin n)),
          exp (-((⌊x * n⌋₊ - a) * r)) / (1 - exp (-r)) := by
        refine (measureReal_mono hset (measure_ne_top _ _)).trans
          ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun A hA ↦ ?_))
        rw [mem_powersetCard_univ] at hA
        simpa only [hA] using binomialRandom_real_le_ncard_reachable_le (p n) A hl0 hl1
          (by simpa [hA] using hn.le)
    _ = n.choose a * (exp (-((⌊x * n⌋₊ - a) * r)) / (1 - exp (-r))) := by simp
    _ ≤ n ^ a * (exp ((a + 1) * r) * exp (-(x * r * n)) / (1 - exp (-r))) := by
        gcongr
        · exact_mod_cast Nat.choose_le_pow n a
        rw [← exp_add, exp_le_exp]
        nlinarith [Nat.lt_floor_add_one (x * n)]
    _ = _ := by ring

/-- **No component exceeds the typical size of the giant.** Let `n p_n → c`, and let `x > 0` with
`1 - e^(-c x) < x`. The probability that `G(n, p_n)` has a component with at least `x n` vertices is
exponentially small in `n`. -/
theorem isBigO_binomialRandom_real_le_componentSize
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c)) (hx0 : 0 < x)
    (hx : 1 - exp (-(c * x)) < x) :
    ∃ r > 0, (fun n : ℕ ↦ G(Fin n, p n).real {G | ∃ v, x * n ≤ G.componentSize v}) =O[atTop]
      fun n : ℕ ↦ exp (-(r * n)) := by
  obtain ⟨r, hr, h⟩ := isBigO_binomialRandom_real_le_ncard_reachable hp hx0 hx
  exact ⟨r, hr, by simpa [card_eq_one, componentSize_eq_ncard] using h 1⟩

/-- **At most one large component.** Let `n p_n → c`, and let `x > 0` with
`1 - e^(-2 c x) < 2 x`. The probability that `G(n, p_n)` has two different components with at least
`x n` vertices each is exponentially small in `n`. -/
theorem isBigO_binomialRandom_real_not_reachable_and_le_componentSize
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c)) (hx0 : 0 < x)
    (hx : 1 - exp (-(c * (2 * x))) < 2 * x) :
    ∃ r > 0, (fun n : ℕ ↦ G(Fin n, p n).real {G | ∃ v w, ¬ G.Reachable v w ∧
      x * n ≤ G.componentSize v ∧ x * n ≤ G.componentSize w}) =O[atTop]
        fun n : ℕ ↦ exp (-(r * n)) := by
  obtain ⟨r, hr, h⟩ := isBigO_binomialRandom_real_le_ncard_reachable hp (by positivity) hx
  refine ⟨r, hr, IsBigO.trans (.of_bound 1 (.of_forall fun n ↦ ?_)) (h 2)⟩
  rw [one_mul, norm_of_nonneg measureReal_nonneg, norm_of_nonneg measureReal_nonneg]
  refine measureReal_mono ?_
  rintro G ⟨v, w, hvw, hv, hw⟩
  -- The vertices reachable from `v` or `w` are those of the two components.
  refine ⟨{v, w}, card_pair fun h ↦ hvw (h ▸ .rfl), ?_⟩
  have hunion : {y | ∃ u ∈ ({v, w} : Finset (Fin n)), G.Reachable u y} =
      {y | G.Reachable v y} ∪ {y | G.Reachable w y} := by
    ext y
    simp
  have hdisj : Disjoint {y | G.Reachable v y} {y | G.Reachable w y} :=
    Set.disjoint_left.2 fun y h₁ h₂ ↦ hvw (h₁.trans h₂.symm)
  rw [hunion, Set.ncard_union_eq hdisj, ← componentSize_eq_ncard, ← componentSize_eq_ncard,
    Nat.cast_add]
  linarith

/-- **At most one component above half the size of the giant.** Let `n p_n → c`, let `ζ > 0` with
`1 - ζ = e^(-c ζ)`, and let `x > ζ / 2`. For every `δ`, the probability that `G(n, p_n)` has two
different components with at least `x n` vertices each is `O(n^(-δ))`. -/
theorem isBigO_binomialRandom_real_not_reachable_and_le_componentSize_rpow
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c)) (hζ0 : 0 < ζ)
    (hζ : 1 - ζ = exp (-(c * ζ))) (hx : ζ / 2 < x) (δ : ℝ) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | ∃ v w, ¬ G.Reachable v w ∧
      x * n ≤ G.componentSize v ∧ x * n ≤ G.componentSize w}) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  obtain ⟨r, hr, h⟩ := isBigO_binomialRandom_real_not_reachable_and_le_componentSize hp
    (by linarith) (one_sub_exp_neg_mul_lt hζ hζ0 (show ζ < 2 * x by linarith))
  refine h.trans ?_
  simpa only [Function.comp_def, neg_mul] using
    (isLittleO_exp_neg_mul_rpow_atTop hr (-δ)).isBigO.comp_tendsto tendsto_natCast_atTop_atTop

/-- **Only one component of a supercritical random graph is larger than logarithmic.** Let
`n p_n → c` with `c > 1`. For every `δ` there is `K > 0` such that the probability that `G(n, p_n)`
has two different components with at least `K log n` vertices each is `O(n^(-δ))`. -/
theorem exists_isBigO_binomialRandom_real_not_reachable_and_mul_log_le_componentSize (hc : 1 < c)
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c)) (δ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ (fun n : ℕ ↦ G(Fin n, p n).real {G | ∃ v w, ¬ G.Reachable v w ∧
      K * log n ≤ G.componentSize v ∧ K * log n ≤ G.componentSize w}) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  lift c to ℝ≥0 using (zero_lt_one.trans hc).le
  obtain ⟨ζ, ⟨hζ0, hζ⟩, -⟩ := existsUnique_pos_one_sub_eq_exp_neg_mul (NNReal.coe_lt_coe.1 hc)
  obtain ⟨α, hα, hαζ⟩ := exists_between (half_lt_self hζ0)
  have hα0 : 0 < α := (half_pos hζ0).trans hα
  -- The gap needs a lower bound for `n p_n`, so we replace `c` by some `b < c` whose root is still
  -- above `α`.
  have hgap : ∀ᶠ b in 𝓝[<] (c : ℝ), α < 1 - exp (-(b * α)) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds |>.eventually_const_lt
      (lt_one_sub_exp_neg_mul hα0 hαζ (by linarith))
  obtain ⟨b, hb, hb1, hbc⟩ := (hgap.and (Ioo_mem_nhdsLT hc)).exists
  lift b to ℝ≥0 using (zero_lt_one.trans hb1).le
  obtain ⟨ξ, ⟨hξ0, hξ⟩, -⟩ := existsUnique_pos_one_sub_eq_exp_neg_mul (NNReal.coe_lt_coe.1 hb1)
  have hαξ : α < ξ := by
    by_contra! h
    rcases h.eq_or_lt with rfl | h
    · linarith
    · exact hb.not_gt (one_sub_exp_neg_mul_lt hξ hξ0 h)
  obtain ⟨K, hK, h⟩ := exists_isBigO_binomialRandom_real_exists_componentSize_mem_Icc hξ hαξ
    ((hp.eventually_const_lt hbc).mono fun _ ↦ le_of_lt) δ
  refine ⟨K, hK, IsBigO.trans (.of_bound 1 (.of_forall fun n ↦ ?_))
    (h.add (isBigO_binomialRandom_real_not_reachable_and_le_componentSize_rpow hp hζ0 hζ hα δ))⟩
  rw [one_mul, norm_of_nonneg measureReal_nonneg,
    norm_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  -- Either one of the two components falls in the gap, or both have more than `α n` vertices.
  rintro G ⟨v, w, hvw, hv, hw⟩
  rcases le_or_gt (G.componentSize v : ℝ) (α * n) with hv' | hv'
  · exact .inl ⟨v, hv, hv'⟩
  rcases le_or_gt (G.componentSize w : ℝ) (α * n) with hw' | hw'
  · exact .inl ⟨w, hw, hw'⟩
  · exact .inr ⟨v, w, hvw, hv'.le, hw'.le⟩

/-- **Only one large component of `G(n, c / n)`.** For `c > 1` there are `K > 0` and `δ > 0` such
that the probability that `G(n, c / n)` has two different components with at least `K log n`
vertices each is `O(n^(-δ))`. -/
theorem exists_isBigO_two_large_components (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ δ : ℝ, 0 < δ ∧ (fun n : ℕ ↦ G(Fin n, edgeProb c n).real
      {G | ∃ v w, ¬ G.Reachable v w ∧ K * log n ≤ G.componentSize v ∧
        K * log n ≤ G.componentSize w}) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  obtain ⟨K, hK, h⟩ := exists_isBigO_binomialRandom_real_not_reachable_and_mul_log_le_componentSize
    hc (tendsto_natCast_mul_edgeProb (zero_lt_one.trans hc).le) 1
  exact ⟨K, hK, 1, one_pos, h⟩

end SimpleGraph
