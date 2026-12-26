/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ReachableCount
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# A supercritical random graph has at most one component above half the size of the giant

Let `n p_n → c`, and let `ζ > 0` be the root of `1 - ζ = e^(-c ζ)`, the survival probability of a
Galton–Watson process with Poisson offspring of mean `c > 1`. In the binomial random graph
`G(n, p_n)` the giant component has about `ζ n` vertices (van der Hofstad, Theorem 4.8). We show
that, up to events whose probability is smaller than any given power of `1 / n`:

* no component has `x n` vertices or more, for `x > ζ`;
* no two different components have `x n` vertices or more each, for `x > ζ / 2`.

Both are cases of one statement: for `x > ζ` and a fixed number `a`, no `a` vertices have `x n` or
more vertices reachable from them. For two vertices in different components, the vertices reachable
from them are those of both components, so two components with `x n` vertices each make `2 x n`
vertices reachable from two vertices. This excludes a second large component without a second
moment. In combination with a gap in the component sizes, which excludes components of
intermediate size, it shows that at most one component has more than a multiple of `log n` vertices.

## Main results

* `SimpleGraph.isBigO_le_ncard_reachable`: few vertices do not reach `x n` vertices for `x > ζ`;
  `SimpleGraph.isBigO_le_componentSize` is the case of one vertex.
* `SimpleGraph.isBigO_not_reachable_and_le_componentSize`: at most one component has `x n` vertices
  or more, for `x > ζ / 2`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorem 4.8, Corollary 4.13 and Lemma 4.14.
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press (2007), Theorem 2.3.2.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability unitInterval
open scoped Topology

namespace SimpleGraph

variable {c ζ x : ℝ} {p : ℕ → I}

/-- If `n p_n → c`, then `(1 - p_n) ^ ⌊x n⌋ → e^(-c x)`. -/
private theorem tendsto_one_sub_pow_floor (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c))
    (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ ⌊x * n⌋₊) atTop (𝓝 (exp (-(c * x)))) := by
  have h₁ : Tendsto (fun n : ℕ ↦ (1 + -(p n : ℝ)) ^ n) atTop (𝓝 (exp (-c))) :=
    tendsto_one_add_pow_exp_of_tendsto (by simpa using hp.neg)
  have h₂ := (tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_natCast_atTop_atTop
  have h := h₁.rpow h₂ (.inl (exp_pos _).ne')
  rw [← exp_mul, neg_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [Function.comp_apply, ← rpow_natCast, ← rpow_mul (by linarith [(p n).property.2]),
    mul_div_cancel₀ _ hn', rpow_natCast, ← sub_eq_add_neg]

/-- The difference of the two sides of the hypothesis of
`binomialRandom_real_le_ncard_reachable_le` at the size `⌊x n⌋`, divided by `n`, tends to
`1 - e^(-c x) - x l`. -/
private theorem tendsto_mean_sub_div (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c))
    (hx : 0 < x) (a : ℕ) (l : ℝ) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) - a) * (1 - (1 - (p n : ℝ)) ^ ⌊x * n⌋₊) -
      ((⌊x * n⌋₊ : ℝ) - a) * l) / n) atTop (𝓝 (1 - exp (-(c * x)) - x * l)) := by
  have ha : Tendsto (fun n : ℕ ↦ (a : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hfloor := (tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_natCast_atTop_atTop
  have h := ((ha.const_sub 1).mul ((tendsto_one_sub_pow_floor hp hx).const_sub 1)).sub
    ((hfloor.sub ha).mul_const l)
  simp only [sub_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [Function.comp_apply]
  field_simp

/-- **Few vertices do not reach too many.** Let `n p_n → c`, let `ζ > 0` with `1 - ζ = e^(-c ζ)`,
and let `x > ζ`. For all `a` and `δ`, the probability that at least `x n` vertices of `G(n, p_n)`
are reachable from some set of `a` vertices is `O(n^(-δ))`. -/
theorem isBigO_le_ncard_reachable (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c))
    (hζ0 : 0 < ζ) (hζ : 1 - ζ = exp (-(c * ζ))) (hx : ζ < x) (a : ℕ) (δ : ℝ) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | ∃ A : Finset (Fin n), #A = a ∧
      x * n ≤ {y | ∃ u ∈ A, G.Reachable u y}.ncard}) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  have hx0 := hζ0.trans hx
  obtain ⟨l, hl, hl1⟩ : ∃ l, max 0 ((1 - exp (-(c * x))) / x) < l ∧ l < 1 :=
    exists_between (max_lt one_pos ((div_lt_one hx0).2 (one_sub_exp_neg_mul_lt hζ hζ0 hx)))
  obtain ⟨hl0, hl⟩ := max_lt_iff.1 hl
  rw [div_lt_iff₀ hx0, mul_comm l] at hl
  set r := l - 1 - log l
  have hr : 0 < r := sub_pos.2 (log_lt_sub_one_of_pos hl0 hl1.ne)
  have hr' : 0 < 1 - exp (-r) := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hr))
  -- The union bound over the sets of `a` vertices costs a factor `n ^ a`.
  have hdecay : (fun n : ℕ ↦ (n : ℝ) ^ a * exp (-(x * r) * n)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
    have h := (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hx0 hr) (-δ - a)).isBigO.comp_tendsto
      tendsto_natCast_atTop_atTop
    refine ((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ a) atTop).mul h).congr' .rfl ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply, rpow_sub (Nat.cast_pos.2 hn), rpow_natCast]
    field_simp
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
    _ ≤ n ^ a * (exp ((a + 1) * r) * exp (-(x * r) * n) / (1 - exp (-r))) := by
        gcongr
        · exact_mod_cast Nat.choose_le_pow n a
        rw [← exp_add, exp_le_exp]
        nlinarith [Nat.lt_floor_add_one (x * n)]
    _ = _ := by ring

/-- **No component exceeds the typical size of the giant.** Let `n p_n → c`, let `ζ > 0` with
`1 - ζ = e^(-c ζ)`, and let `x > ζ`. For every `δ`, the probability that `G(n, p_n)` has a component
with at least `x n` vertices is `O(n^(-δ))`. -/
theorem isBigO_le_componentSize (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c))
    (hζ0 : 0 < ζ) (hζ : 1 - ζ = exp (-(c * ζ))) (hx : ζ < x) (δ : ℝ) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | ∃ v, x * n ≤ G.componentSize v}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  simpa [card_eq_one, componentSize_eq_ncard] using
    isBigO_le_ncard_reachable hp hζ0 hζ hx 1 δ

/-- **At most one large component.** Let `n p_n → c`, let `ζ > 0` with `1 - ζ = e^(-c ζ)`, and let
`x > ζ / 2`. For every `δ`, the probability that `G(n, p_n)` has two different components with at
least `x n` vertices each is `O(n^(-δ))`. -/
theorem isBigO_not_reachable_and_le_componentSize
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 c)) (hζ0 : 0 < ζ)
    (hζ : 1 - ζ = exp (-(c * ζ))) (hx : ζ / 2 < x) (δ : ℝ) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | ∃ v w, ¬ G.Reachable v w ∧
      x * n ≤ G.componentSize v ∧ x * n ≤ G.componentSize w}) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  refine IsBigO.trans (.of_bound 1 (.of_forall fun n ↦ ?_))
    (isBigO_le_ncard_reachable hp hζ0 hζ (show ζ < 2 * x by linarith) 2 δ)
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

end SimpleGraph
