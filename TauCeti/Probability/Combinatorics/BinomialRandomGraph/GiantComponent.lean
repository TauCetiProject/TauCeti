/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.MaxComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LargeComponentCount
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.SmallComponents
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Supercritical
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TotalProgeny
import TauCeti.Probability.Combinatorics.GiantComponent
import TauCeti.Probability.GaltonWatson.BinomialPoisson
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# The giant component of a supercritical binomial random graph

Let `ζ > 0` solve `1 - ζ = e^(-c ζ)`. Such a `ζ` exists exactly when `c > 1`, and it is then the
survival probability of a Galton–Watson process with Poisson offspring of mean `c`. This file shows
that `G(n, p_n)` with `n p_n` close to `c` has a unique giant component, which contains about `ζ n`
vertices: for every `a < 1` and `δ < 2 a - 1`, there is `K > 0` such that, up to a probability
`O(n ^ (-δ))`, exactly one component has at least `K log n` vertices, it is a largest component, and
its size is within `n ^ a` of `ζ n`.

The proof counts the vertices in components with at least `k = ⌈K log n⌉` vertices.

* The component of a vertex has at least `k` vertices with probability `ζ` up to an error of order
  `(log n)² / n + |n p_n - c| log n`, by comparison with binomial and then with Poisson branching
  processes. So the mean of the count is `ζ n + o(n ^ a)`.
* The count is concentrated around its mean on every scale `n ^ a'` with `a' > 1 / 2`.
* No component has between `K log n` and `α n` vertices, where `ζ / 2 < α < ζ`. So the vertices
  counted all lie in one component.

The error in `n p_n` that is allowed is `|n p_n - c| = O(n ^ (-b))` with `b > 1 - a`. Some rate is
needed, because the size of the giant component of `G(n, p_n)` follows the root `ζ` belonging to
`n p_n`, and not the one belonging to the limit `c`.

## Main results

* `SimpleGraph.isBigO_binomialRandom_real_rpow_le_abs_card_mul_log_le_componentSize_sub`: the number
  of vertices in components with at least `K log n` vertices is within `n ^ a` of `ζ n`.
* `SimpleGraph.exists_isBigO_binomialRandom_real_not_exists_giant_component`: existence, uniqueness
  and size of the giant component.
* `SimpleGraph.isBigO_binomialRandom_real_rpow_le_abs_maxComponentSize_sub`: the size of the largest
  component is within `n ^ a` of `ζ n`.
* `SimpleGraph.exists_isBigO_abs_maxComponentSize_sub`: the same for the edge probabilities `c / n`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), §4.4: Proposition 4.9, Corollary 4.11, Lemma 4.14 and
  Theorem 4.8.
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press (2007), Theorem 2.3.2.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real unitInterval
  TauCeti.Probability
open scoped NNReal Topology

namespace SimpleGraph

/-- The probability that the component of a vertex of `G(V, p)` has at least `k` vertices, compared
with the survival probability of a Galton–Watson process with Poisson offspring of mean `r`. -/
private theorem abs_binomialRandom_real_le_componentSize_sub_le {V : Type*} [Fintype V] (p : I)
    (v : V) {r : ℝ≥0} (hr : 1 < r) {k : ℕ} (hk : 1 ≤ k) :
    |G(V, p).real {G | k ≤ G.componentSize v} - (1 - (poissonMeasure r).extinctionProb)| ≤
      (Fintype.card V * (p : ℝ) ^ 2 + |Fintype.card V * (p : ℝ) - r| + k * p) * k +
        exp (-(k * (r - 1 - log r))) / (1 - exp (-(r - 1 - log r))) := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp := nonneg p
  have hI : 0 < 1 - exp (-(r - 1 - log r)) := sub_pos.2 <| exp_lt_one_iff.2 <|
    neg_neg_of_pos <| sub_pos.2 (log_lt_sub_one_of_pos (one_pos.trans hr') hr'.ne')
  -- The two offspring laws `Bin(m, p)` that are needed satisfy `|V| - k ≤ m ≤ |V|`.
  have key (m : ℕ) (hm : m ≤ Fintype.card V) (hm' : Fintype.card V ≤ m + k) :
      |(markovChainLaw (Measure.dirac 1) (Measure.gwKernel Bin(m, p))).real
          {x | (k : ℕ∞) ≤ totalProgeny x} - (1 - (poissonMeasure r).extinctionProb)| ≤
        (Fintype.card V * (p : ℝ) ^ 2 + |Fintype.card V * (p : ℝ) - r| + k * p) * k +
          exp (-(k * (r - 1 - log r))) / (1 - exp (-(r - 1 - log r))) := by
    have hm : (m : ℝ) ≤ Fintype.card V := by exact_mod_cast hm
    have hm' : (Fintype.card V : ℝ) ≤ m + k := by exact_mod_cast hm'
    refine (Measure.isGaltonWatson_coord
      |>.abs_measureReal_le_totalProgeny_sub_one_sub_extinctionProb_le_of_binomial
        (one_pos.trans hr) hr.ne' hk).trans ?_
    have hmean : |m * (p : ℝ) - r| ≤ |Fintype.card V * (p : ℝ) - r| + k * p := by
      refine (abs_sub_le _ (Fintype.card V * (p : ℝ)) _).trans ?_
      rw [add_comm, ← sub_mul, abs_mul, abs_of_nonneg hp, abs_sub_comm (m : ℝ),
        abs_of_nonneg (sub_nonneg.2 hm)]
      gcongr
      linarith
    have hsqrt : 1 ≤ √(2 * π * k) := one_le_sqrt.2 (by nlinarith [two_le_pi])
    refine add_le_add ?_ (div_le_div_of_nonneg_left (exp_pos _).le hI
      (le_mul_of_one_le_right hI.le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hr'.le hk') hsqrt)))
    rw [add_assoc]
    gcongr
    linarith
  have hupper := ENNReal.toReal_mono (measure_ne_top _ _)
    (binomialRandom_le_componentSize_le p v (Nat.sub_le _ 1) k)
  have hlower := ENNReal.toReal_mono (measure_ne_top _ _)
    (le_binomialRandom_le_componentSize p v (m := Fintype.card V - k) (k := k) (by omega))
  have h₁ := abs_le.1 (key _ le_rfl (Nat.le_add_right _ _))
  have h₂ := abs_le.1 (key _ (Nat.sub_le _ k) (by omega))
  rw [← measureReal_def, ← measureReal_def] at hupper hlower
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The mean number of vertices of `G(n, p n)` in components with at least `K log n` vertices is
`ζ n + o(n ^ a)`. -/
private theorem isLittleO_integral_card_le_componentSize_sub {c : ℝ≥0} (hc : 1 < c) {p : ℕ → I}
    {K a b : ℝ} (hK : 0 < K) (hKc : 1 ≤ K * (c - 1 - log c)) (ha : 0 < a) (hb : 1 - a < b)
    (hk : (fun n : ℕ ↦ (⌈K * log n⌉₊ : ℝ)) =O[atTop] fun n : ℕ ↦ log n)
    (hp1 : (fun n : ℕ ↦ (n * p n : ℝ)) =O[atTop] fun _ ↦ (1 : ℝ))
    (hp : (fun n : ℕ ↦ n * (p n : ℝ) - c) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-b)) :
    (fun n : ℕ ↦ ∫ G, (#{w | ⌈K * log n⌉₊ ≤ G.componentSize w} : ℝ) ∂G(Fin n, p n) -
      (1 - (poissonMeasure c).extinctionProb) * n) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ a := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  set k : ℕ → ℕ := fun n ↦ ⌈K * log n⌉₊
  set D := (1 - exp (-(c - 1 - log c)))⁻¹
  -- The three parts of the error, each of smaller order than `n ^ a`.
  have h₁ : (fun n : ℕ ↦ ((n * p n) * (n * p n) + (n * p n) * k n : ℝ) * k n) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ a := by
    have hone : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] fun n : ℕ ↦ log n :=
      (isLittleO_const_log_atTop.comp_tendsto hcast).isBigO
    refine IsBigO.trans_isLittleO ?_ ((isLittleO_log_rpow_rpow_atTop 2 ha).comp_tendsto hcast)
    simp_rw [Function.comp_def, rpow_two, sq]
    refine IsBigO.mul (.add ?_ (by simpa using hp1.mul hk)) hk
    exact (hp1.mul hp1).trans (by simpa using hone)
  have h₂ : (fun n : ℕ ↦ (n * |n * (p n : ℝ) - c|) * k n) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ a := by
    refine (((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul hp.abs_left).mul hk).trans_isLittleO ?_
    have h := (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (1 - b)) atTop).mul_isLittleO
      ((isLittleO_log_rpow_atTop (by linarith : 0 < a - (1 - b))).comp_tendsto hcast)
    refine h.congr' ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with n hn <;>
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    · simp [sub_eq_add_neg, rpow_add hn']
    · simp [← rpow_add hn']
  have h₃ : (fun _ : ℕ ↦ D) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ a :=
    isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
      ((tendsto_rpow_atTop ha).comp hcast)))
  refine IsBigO.trans_isLittleO (.of_norm_eventuallyLE ?_) ((h₁.add h₂).add h₃)
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := one_pos.trans hn1
  have hk1 : 1 ≤ k n := Nat.one_le_ceil_iff.2 (mul_pos hK (log_pos hn1))
  have hI : 0 ≤ c - 1 - log c := (pos_of_mul_pos_right (one_pos.trans_le hKc) hK.le).le
  have hD : 0 ≤ D := inv_nonneg.2 (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hI)))
  -- The exponential error is at most `D / n`.
  have htail : exp (-(k n * (c - 1 - log c))) ≤ (n : ℝ)⁻¹ := by
    rw [← exp_log (inv_pos.2 hn0), log_inv, exp_le_exp, neg_le_neg_iff]
    linarith [mul_le_mul_of_nonneg_right hKc (log_pos hn1).le,
      mul_le_mul_of_nonneg_right (Nat.le_ceil (K * log n)) hI]
  let v : Fin n := ⟨0, by omega⟩
  have h := abs_binomialRandom_real_le_componentSize_sub_le (p n) v hc hk1
  rw [integral_card_le_componentSize (p n) v, Fintype.card_fin, mul_comm _ (n : ℝ), ← mul_sub,
    norm_eq_abs, abs_mul, abs_of_pos hn0]
  rw [Fintype.card_fin, div_eq_mul_inv] at h
  calc _ ≤ n * ((n * (p n : ℝ) ^ 2 + |n * (p n : ℝ) - c| + k n * p n) * k n + (n : ℝ)⁻¹ * D) := by
        gcongr
        exact h.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- **The number of vertices in large components.** Let `ζ > 0` solve `1 - ζ = e^(-c ζ)`, let
`a ≤ 1` and `δ < 2 a - 1`, let `K (c - 1 - log c) ≥ 1`, and let the edge probabilities satisfy
`n p_n = c + O(n ^ (-b))` with `b > 1 - a`. The number of vertices of `G(n, p_n)` in components with
at least `K log n` vertices differs from `ζ n` by at least `n ^ a` with probability
`O(n ^ (-δ))`. -/
theorem isBigO_binomialRandom_real_rpow_le_abs_card_mul_log_le_componentSize_sub {c ζ : ℝ}
    (hζ0 : 0 < ζ) (hζ : 1 - ζ = exp (-(c * ζ))) {p : ℕ → I} {K a b δ : ℝ}
    (hK : 1 ≤ K * (c - 1 - log c)) (ha : a ≤ 1) (hb : 1 - a < b)
    (hp : (fun n : ℕ ↦ n * (p n : ℝ) - c) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-b))
    (hδ : δ < 2 * a - 1) :
    (fun n : ℕ ↦ G(Fin n, p n).real
      {G | (n : ℝ) ^ a ≤ |(#{w | K * log n ≤ (G.componentSize w : ℝ)} : ℝ) - ζ * n|}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · -- There is nothing to prove, since `n ^ (-δ) ≥ 1`.
    refine .of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [norm_of_nonneg measureReal_nonneg, norm_of_nonneg (by positivity)]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (measureReal_le_one.trans (one_le_rpow hn' (neg_nonneg.2 hδ0))).trans_eq (one_mul _).symm
  -- The root `ζ` is the survival probability for Poisson offspring of mean `c > 1`.
  have hc0 := one_pos.trans (one_lt_of_one_sub_eq_exp_neg_mul hζ0 hζ)
  have hI : 0 ≤ c - 1 - log c := sub_nonneg.2 (log_le_sub_one_of_pos hc0)
  lift c to ℝ≥0 using hc0.le
  obtain ⟨hc, hζq⟩ := (pos_and_one_sub_eq_exp_neg_mul_iff c).1 ⟨hζ0, hζ⟩
  have hK0 : 0 < K := pos_of_mul_pos_left (one_pos.trans_le hK) hI
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hk : (fun n : ℕ ↦ (⌈K * log n⌉₊ : ℝ)) =O[atTop] fun n : ℕ ↦ log n :=
    (isEquivalent_nat_ceil.comp_tendsto ((tendsto_log_atTop.comp hcast).const_mul_atTop
      hK0)).isBigO.trans (isBigO_const_mul_self K _ _)
  have hp1 := (tendsto_sub_nhds_zero_iff.1 (hp.trans_tendsto
    ((tendsto_rpow_neg_atTop (by linarith : 0 < b)).comp hcast))).isBigO_one ℝ
  have hmean := isLittleO_integral_card_le_componentSize_sub hc hK0 hK (by linarith) hb hk hp1 hp
  rw [← hζq] at hmean
  -- The count is concentrated on a scale `n ^ a'` with `a' < a`.
  obtain ⟨a', ha', ha'a⟩ := exists_between (by linarith : (1 + δ) / 2 < a)
  have hscale := (TauCeti.isLittleO_rpow_rpow_atTop ha'a).comp_tendsto hcast
  refine (IsBigO.of_norm_eventuallyLE ?_).trans
    (isBigO_binomialRandom_real_rpow_le_abs_card_le_componentSize_sub_integral hp1 hk
      (by linarith : δ < 2 * a' - 1))
  filter_upwards [hmean.def (by norm_num : (0 : ℝ) < 1 / 2),
    hscale.def (by norm_num : (0 : ℝ) < 1 / 2)] with n hmn hsn
  rw [norm_of_nonneg measureReal_nonneg]
  refine measureReal_mono fun G hG ↦ ?_
  simp only [Set.mem_ofPred_eq, ← Nat.ceil_le, Function.comp_apply, norm_eq_abs] at hG hmn hsn ⊢
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ a)] at hmn hsn
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ a')] at hsn
  linarith [abs_sub_le (#{w | ⌈K * log n⌉₊ ≤ G.componentSize w} : ℝ)
    (∫ H, (#{w | ⌈K * log n⌉₊ ≤ H.componentSize w} : ℝ) ∂G(Fin n, p n)) (ζ * n)]

/-- The gap in the component sizes when `n p_n` only converges to `c`: the lower bound on `n p_n`
that the gap needs holds with some `c' < c` for which `α` is still below the root. -/
private theorem exists_isBigO_componentSize_mem_Icc_of_tendsto {c ζ α : ℝ}
    (hζ : 1 - ζ = exp (-(c * ζ))) (hα0 : 0 < α) (hα : α < ζ) {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (δ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ (fun n : ℕ ↦ G(Fin n, p n).real
        {G | ∃ v, (G.componentSize v : ℝ) ∈ Set.Icc (K * log n) (α * n)}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  obtain ⟨β, hαβ, hβ⟩ := exists_between hα
  have hβ0 := hα0.trans hαβ
  have hlt := lt_one_sub_exp_neg_mul hβ0 hβ (by linarith)
  have hβ1 : 0 < 1 - β := (exp_pos (-(c * β))).trans (by linarith)
  -- The number `c'` whose root is `β`.
  refine exists_isBigO_binomialRandom_real_exists_componentSize_mem_Icc (c := -log (1 - β) / β)
    (by rw [div_mul_cancel₀ _ hβ0.ne', neg_neg, exp_log hβ1]) hαβ ?_ δ
  refine (hp.eventually_const_lt ?_).mono fun _ ↦ le_of_lt
  rw [div_lt_iff₀ hβ0, neg_lt, lt_log_iff_exp_lt hβ1]
  linarith

/-- **The giant component.** Let `ζ > 0` solve `1 - ζ = e^(-c ζ)`, let `a < 1` and `δ < 2 a - 1`,
and let the edge probabilities satisfy `n p_n = c + O(n ^ (-b))` with `b > 1 - a`. Then there is
`K > 0` such that, except with probability `O(n ^ (-δ))`, the graph `G(n, p_n)` has exactly one
component with at least `K log n` vertices, which is a largest component and has size within `n ^ a`
of `ζ n`. -/
theorem exists_isBigO_binomialRandom_real_not_exists_giant_component {c ζ : ℝ} (hζ0 : 0 < ζ)
    (hζ : 1 - ζ = exp (-(c * ζ))) {p : ℕ → I} {a b δ : ℝ} (ha : a < 1) (hb : 1 - a < b)
    (hp : (fun n : ℕ ↦ n * (p n : ℝ) - c) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-b))
    (hδ : δ < 2 * a - 1) :
    ∃ K : ℝ, 0 < K ∧ (fun n : ℕ ↦ G(Fin n, p n).real
      {G | ¬ ∃ v, (∀ w, K * log n ≤ (G.componentSize w : ℝ) ↔ G.Reachable v w) ∧
        (∀ w, G.componentSize w ≤ G.componentSize v) ∧
          |(G.componentSize v : ℝ) - ζ * n| < (n : ℝ) ^ a}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  have hpc : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c) := tendsto_sub_nhds_zero_iff.1
    (hp.trans_tendsto ((tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop))
  have hc := one_lt_of_one_sub_eq_exp_neg_mul hζ0 hζ
  have hI : 0 < c - 1 - log c := sub_pos.2 (log_lt_sub_one_of_pos (one_pos.trans hc) hc.ne')
  -- Choose `K` so large that there is a gap and that the count is close to `ζ n`.
  obtain ⟨α, hα, hαζ⟩ := exists_between (half_lt_self hζ0)
  obtain ⟨K₀, hK₀, hgap⟩ :=
    exists_isBigO_componentSize_mem_Icc_of_tendsto hζ ((half_pos hζ0).trans hα) hαζ hpc δ
  set K := max K₀ (1 / (c - 1 - log c))
  have hcount := isBigO_binomialRandom_real_rpow_le_abs_card_mul_log_le_componentSize_sub hζ0 hζ
    ((div_le_iff₀ hI).1 (le_max_right K₀ _)) ha.le hb hp hδ
  refine ⟨K, lt_max_of_lt_left hK₀, (IsBigO.of_norm_eventuallyLE ?_).trans (hgap.add hcount)⟩
  filter_upwards [TauCeti.RandomGraph.eventually_measureReal_not_exists_giant_component_le
    (fun n ↦ G(Fin n, p n)) (fun n ↦ K * log n) hζ0 hα ha, eventually_ge_atTop 1] with n hn hn1
  rw [norm_of_nonneg measureReal_nonneg]
  -- Raising the threshold makes the interval of forbidden sizes smaller.
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn1)
  refine hn.trans (add_le_add (measureReal_mono ?_) le_rfl)
  rintro G ⟨v, hv⟩
  exact ⟨v, (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog).trans hv.1, hv.2⟩

/-- **The size of the largest component of a supercritical random graph.** Let `ζ > 0` solve
`1 - ζ = e^(-c ζ)`, let `a < 1` and `δ < 2 a - 1`, and let the edge probabilities satisfy
`n p_n = c + O(n ^ (-b))` with `b > 1 - a`. The size of the largest component of `G(n, p_n)` differs
from `ζ n` by at least `n ^ a` with probability `O(n ^ (-δ))`. -/
theorem isBigO_binomialRandom_real_rpow_le_abs_maxComponentSize_sub {c ζ : ℝ} (hζ0 : 0 < ζ)
    (hζ : 1 - ζ = exp (-(c * ζ))) {p : ℕ → I} {a b δ : ℝ} (ha : a < 1) (hb : 1 - a < b)
    (hp : (fun n : ℕ ↦ n * (p n : ℝ) - c) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-b))
    (hδ : δ < 2 * a - 1) :
    (fun n : ℕ ↦ G(Fin n, p n).real
      {G | (n : ℝ) ^ a ≤ |(G.maxComponentSize : ℝ) - ζ * n|}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  obtain ⟨K, -, h⟩ :=
    exists_isBigO_binomialRandom_real_not_exists_giant_component hζ0 hζ ha hb hp hδ
  refine (IsBigO.of_norm_le fun n ↦ ?_).trans h
  rw [norm_of_nonneg measureReal_nonneg]
  refine measureReal_mono fun G hG ⟨v, _, hmax, hv⟩ ↦ hv.not_ge ?_
  rwa [(G.componentSize_le_maxComponentSize v).antisymm (maxComponentSize_le_iff.2 hmax)]

/-- **The giant component of `G(n, c / n)`.** Let `ζ > 0` solve `1 - ζ = e^(-c ζ)`, which forces
`c > 1`, and let `1 / 2 < a < 1`. There is `δ > 0` such that the size of the largest component of
`G(n, c / n)`, with `c / n` clipped to `[0, 1]`, differs from `ζ n` by at least `n ^ a` with
probability `O(n ^ (-δ))`. -/
theorem exists_isBigO_abs_maxComponentSize_sub {c ζ : ℝ} (hζ0 : 0 < ζ)
    (hζ : 1 - ζ = exp (-(c * ζ))) {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ (fun n : ℕ ↦ G(Fin n, Set.projIcc 0 1 zero_le_one (c / n)).real
      {G | (n : ℝ) ^ a ≤ |(G.maxComponentSize : ℝ) - ζ * n|}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (by linarith : 0 < 2 * a - 1)
  refine ⟨δ, hδ0, isBigO_binomialRandom_real_rpow_le_abs_maxComponentSize_sub hζ0 hζ ha1
    (by linarith : 1 - a < 1) (EventuallyEq.trans_isBigO ?_ (isBigO_zero _ _)) hδ⟩
  have hc := one_pos.trans (one_lt_of_one_sub_eq_exp_neg_mul hζ0 hζ)
  filter_upwards [eventually_ge_atTop ⌈c⌉₊, eventually_gt_atTop 0] with n hcn hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Set.projIcc_of_mem _ ⟨by positivity, (div_le_one hn0).2 (Nat.ceil_le.1 hcn)⟩,
    mul_div_cancel₀ _ hn0.ne', sub_self]

end SimpleGraph
