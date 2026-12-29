/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Subcritical
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regression examples: the largest component of a subcritical binomial random graph

* In `G(1000, 1/2000)` a component of more than `100` vertices has probability less than `10⁻⁵`.
* The largest component of `G(n, c/n)`, with `c/n` clipped to `[0, 1]` and `0 < c < 1`, has more
  than `a log n` vertices with probability tending to `0`, for every `a > 1 / (c - 1 - log c)`. The
  same holds for `G(n, c/(n-1))`, whose expected degree is `c`.
* The largest component of `G(n, 1/(2n))` has between `5.17 log n` and `5.18 log n` vertices with
  probability tending to `1`, as `1 / (1/2 - 1 - log (1/2)) = 1 / (log 2 - 1/2) = 5.177...`.
* The hypothesis `0 < c` is needed for the convergence in probability of the largest component,
  divided by `log n`, to `1 / (c - 1 - log c)`: at `c = 0` that number is `-1`, as `log 0 = 0`.
* If `n p_n → 1/2`, then the largest component of `G(n, p_n)` has at least `10 log n` vertices with
  probability `O(n ^ (-9/10))`. Here the edge probabilities need not be at most `1/(2n)`.
* If `n p_n ≥ 1` for large `n`, then for every `a` and every `δ < 1` the largest component of
  `G(n, p_n)` has fewer than `a log n` vertices with probability `O(n ^ (-δ))`.
* The largest component of the edgeless graph on two vertices has one vertex, and that of the
  complete graph has two.
-/

public section

open Asymptotics Filter MeasureTheory Real SimpleGraph Topology unitInterval

namespace TauCeti.Examples.BinomialRandomGraph

-- At `l = 1/2` the bound is `1000 e^{-100 (log 2 - 1/2)} = 1000 e^{50} / 2^{100}`.
example (p : I) (hp : (p : ℝ) = 1 / 2000) :
    G(Fin 1000, p).real {G | 100 < G.maxComponentSize} < 1 / 10 ^ 5 := by
  refine (binomialRandom_real_lt_maxComponentSize_le (m := 1000) (l := 1 / 2) (by simp)
    (by norm_num) (by rw [hp]; norm_num) 100).trans_lt ?_
  have hexp : exp (-((100 : ℕ) * (1 / 2 - 1 - log (1 / 2)))) = exp 1 ^ 50 / 2 ^ 100 := by
    rw [← exp_natCast_mul, eq_div_iff (by positivity),
      ← exp_log (show (0 : ℝ) < 2 ^ 100 by positivity), ← exp_add, log_pow, one_div, log_inv]
    push_cast
    ring_nf
  have he : exp 1 ^ 50 < 2.7182818286 ^ 50 :=
    pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
  rw [hexp, Fintype.card_fin]
  calc _ < ((1000 : ℕ) : ℝ) * (2.7182818286 ^ 50 / 2 ^ 100) := by gcongr
    _ < _ := by norm_num

-- The edge probabilities `c / n`.
example {c a : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ha : 1 / (c - 1 - log c) < a) :
    Tendsto (fun n : ℕ ↦ G(Fin n, TauCeti.RandomGraph.edgeProb c n).real
      {G | a < G.maxComponentSize / log n}) atTop (𝓝 0) :=
  tendsto_binomialRandom_real_lt_maxComponentSize_div_log hc0 hc1 ha
    (.of_forall fun n ↦ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le n 1))
      (TauCeti.RandomGraph.edgeProb c n).property.1).trans
        (TauCeti.RandomGraph.natCast_mul_edgeProb_le hc0.le n))

-- Only the expected degree `(n - 1) p_n` matters, so `p_n = c / (n - 1)` has the same bound.
example {c a : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ha : 1 / (c - 1 - log c) < a) :
    Tendsto (fun n : ℕ ↦ G(Fin n, TauCeti.RandomGraph.edgeProb c (n - 1)).real
      {G | a < G.maxComponentSize / log n}) atTop (𝓝 0) :=
  tendsto_binomialRandom_real_lt_maxComponentSize_div_log hc0 hc1 ha
    (.of_forall fun n ↦ TauCeti.RandomGraph.natCast_mul_edgeProb_le hc0.le (n - 1))

/-- The rate `c - 1 - log c` at `c = 1/2`. -/
theorem rate_half : (1 / 2 : ℝ) - 1 - log (1 / 2) = log 2 - 1 / 2 := by
  rw [one_div, log_inv]
  ring

-- The largest component of `G(n, 1/(2n))`.
example : Tendsto (fun n : ℕ ↦ G(Fin n, TauCeti.RandomGraph.edgeProb (1 / 2) n).real
    {G | 5.17 * log n ≤ G.maxComponentSize ∧ G.maxComponentSize ≤ 5.18 * log n}) atTop (𝓝 1) := by
  have h2 := log_two_gt_d9
  have h2' := log_two_lt_d9
  have hlow : 5.177 < 1 / (log 2 - 1 / 2) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hupp : 1 / (log 2 - 1 / 2) < 5.178 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have h := (tendsto_maxComponentSize_div_log (c := 1 / 2) (ε := 0.002) (by norm_num)
    (by norm_num) (by norm_num)).const_sub 1
  rw [sub_zero, rate_half] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hlog : 0 < log n := log_pos (Nat.one_lt_cast.2 hn)
  rw [← probReal_compl_eq_one_sub .of_discrete]
  refine measureReal_mono fun G hG ↦ ?_
  have hG' := abs_le.1 (not_lt.1 (Set.notMem_ofPred_iff.1 hG))
  rw [Set.mem_ofPred_eq, ← le_div_iff₀ hlog, ← div_le_iff₀ hlog]
  constructor <;> linarith

-- At `c = 0` a deviation from `1 / (c - 1 - log c) = -1` by more than `1/2` is certain.
example : Tendsto (fun n : ℕ ↦ G(Fin n, TauCeti.RandomGraph.edgeProb 0 n).real
    {G | 1 / 2 < |G.maxComponentSize / log n - 1 / (0 - 1 - log 0)|}) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr fun n ↦ ?_
  have (G : SimpleGraph (Fin n)) :
      1 / 2 < |G.maxComponentSize / log n - 1 / (0 - 1 - log 0)| := by
    have : 0 ≤ G.maxComponentSize / log n :=
      div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg n)
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    rw [log_zero]
    linarith
  rw [Set.eq_univ_of_forall fun G ↦ Set.mem_ofPred.2 (this G), probReal_univ]

-- A polynomial bound for edge probabilities that approach `1/(2n)` from either side.
example {p : ℕ → I} (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 (1 / 2))) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | 10 ≤ G.maxComponentSize / log n}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(9 / 10) : ℝ) := by
  have h2 := log_two_gt_d9
  have hupp : 1 / (log 2 - 1 / 2) < 5.18 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have h := isBigO_binomialRandom_real_lt_abs_maxComponentSize_div_log_sub (ε := 4.8)
    (δ := 9 / 10) (by norm_num) (by norm_num) hp (by rw [rate_half]; linarith)
  refine IsBigO.trans (.of_norm_le fun n ↦ ?_) h
  rw [norm_of_nonneg measureReal_nonneg]
  refine measureReal_mono fun G hG ↦ Set.mem_ofPred.2 (lt_of_lt_of_le ?_ (le_abs_self _))
  rw [rate_half]
  linarith [Set.mem_ofPred.1 hG]

-- The lower tail needs neither `c < 1` nor convergence of `n p_n`: at `c = 1` the rate is `0`.
example {a δ : ℝ} (hδ : δ < 1) {p : ℕ → I} (hp : ∀ᶠ n : ℕ in atTop, 1 ≤ n * (p n : ℝ)) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | G.maxComponentSize / log n < a}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) :=
  isBigO_binomialRandom_real_maxComponentSize_div_log_lt one_pos hp (by simpa using hδ)

-- The edgeless and the complete graph on two vertices.
example : (⊥ : SimpleGraph (Fin 2)).maxComponentSize = 1 :=
  le_antisymm (maxComponentSize_le_iff.2 fun v ↦
    componentSize_le_card (s := {v}) (by simp) (by simp)) ((maxComponentSize_pos_iff _).2 ⟨0⟩)

example : (⊤ : SimpleGraph (Fin 2)).maxComponentSize = 2 :=
  le_antisymm (maxComponentSize_le_card _)
    ((card_le_componentSize (G := ⊤) (v := (0 : Fin 2)) (s := Finset.univ)
      fun w _ ↦ connected_top.preconnected 0 w).trans (componentSize_le_maxComponentSize _ _))

end TauCeti.Examples.BinomialRandomGraph
