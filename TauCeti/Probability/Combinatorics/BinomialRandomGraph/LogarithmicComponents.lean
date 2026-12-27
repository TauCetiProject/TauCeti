/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TotalProgeny
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Probability.GaltonWatson.BorelTail

/-!
# Components of logarithmic size in a sparse binomial random graph

Let `n p_n → c > 0`, and let `I_c = c - 1 - log c` be the Cramér rate of the Poisson law of mean `c`
at `1`. The component of a vertex of `G(n, p_n)` has at least `k` vertices with probability at least
`n ^ (-b)`, for every `b > a I_c`, all large `n` and all `k ≤ a log n`. The expected number of
vertices in components with at least `k` vertices is therefore at least `n ^ (1 - b)`; for
`a < 1 / I_c` it tends to infinity.

For `0 < c < 1` this is the first-moment half of the lower bound `log n / I_c` on the size of the
largest component: components of `a log n` vertices are expected for every `a < 1 / I_c`. The
bounds hold for `c ≥ 1` as well.

The component of a vertex dominates the total progeny of a branching process with binomial
offspring, whose law is bounded below by Dwass's formula and Stirling's formula.

## Main results

* `SimpleGraph.le_binomialRandom_real_le_componentSize`: the explicit lower bound
  `P(componentSize G v ≥ k) ≥ e ^ (-k J) / (e l k √k)` for every finite graph.
* `SimpleGraph.eventually_rpow_neg_le_binomialRandom_real_le_componentSize`: the bound `n ^ (-b)`,
  uniformly in the vertex and in `k ≤ a log n`.
* `SimpleGraph.eventually_rpow_le_integral_card_le_componentSize`: the bound `n ^ (1 - b)` for the
  expected number of vertices in components with at least `k` vertices.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Section 4.3.3 and Theorem 4.5.
-/

public section

open Asymptotics Filter Finset MeasureTheory Measure ProbabilityTheory Real unitInterval
open TauCeti.Probability
open scoped Topology

namespace SimpleGraph

/-- **Exponential lower bound for the component of a vertex.** Let `p < 1`, let `m = |V| - k`
(truncated) and `l = m p`. The component of a vertex `v` of `G(V, p)` has at least `k` vertices with
probability at least `e ^ (-k J) / (e l k √k)`, where `J = (m + 1) p / (1 - p) - 1 - log l`. For
`k ≥ |V|` the left side is `0` by the convention `x / 0 = 0`. -/
theorem le_binomialRandom_real_le_componentSize {V : Type*} [Fintype V] {p : I} (hp : p < 1)
    (v : V) (k : ℕ) :
    exp (-(k * (((Fintype.card V - k : ℕ) + 1) * p / (1 - p) - 1 -
        log ((Fintype.card V - k : ℕ) * p)))) /
      (exp 1 * ((Fintype.card V - k : ℕ) * p) * k * √k) ≤
      G(V, p).real {G | k ≤ G.componentSize v} := by
  rcases le_total (Fintype.card V) k with hk | hk
  · simp [Nat.sub_eq_zero_of_le hk]
  refine (isGaltonWatson_coord.le_measureReal_totalProgeny_eq_of_binomial hp k).trans ?_
  refine ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono fun x hx ↦ ?_).trans
    (le_binomialRandom_le_componentSize p v (m := Fintype.card V - k + 1) (k := k) (by omega)))
  exact (Set.mem_ofPred.1 hx).ge

section Asymptotic

variable {p : ℕ → I} {a b c : ℝ}

/-- The explicit lower bound at a vertex of a graph with `n` vertices, simplified for `k ≤ a log n`:
the rate is at most `r`, and the mean of the offspring law is at most `d`. -/
private lemma rpow_div_le_binomialRandom_real {n k : ℕ} {p : I} {r d : ℝ} (hn : 0 < n)
    (hk1 : 1 ≤ k) (hk : k ≤ a * log n) (hp : p < 1) (hr : 0 ≤ r)
    (hl : 0 < (n - a * log n) * (p : ℝ)) (hd : n * (p : ℝ) ≤ d)
    (hrate : n * (p : ℝ) / (1 - p) - 1 - log ((n - a * log n) * (p : ℝ)) ≤ r) (v : Fin n) :
    (n : ℝ) ^ (-(a * r)) / (exp 1 * d * (a * log n) ^ 2) ≤
      G(Fin n, p).real {G | k ≤ G.componentSize v} := by
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := by
    refine (p.property.1).lt_of_ne fun h ↦ ?_
    simp [← h] at hl
  have hq : (0 : ℝ) < 1 - p := sub_pos.2 hp
  have hkn : k ≤ n := by
    have := pos_of_mul_pos_left hl hp0.le
    exact_mod_cast (hk.trans (sub_pos.1 this).le)
  have key := le_binomialRandom_real_le_componentSize hp v k
  rw [Fintype.card_fin] at key
  have hcast : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hkn
  rw [hcast] at key
  refine le_trans ?_ key
  -- The mean `l = (n - k) p` lies between `(n - a log n) p` and `n p`.
  have hl₁ : (n - a * log n) * (p : ℝ) ≤ (n - k) * p := by gcongr
  have hl₂ : (n - k) * (p : ℝ) ≤ d := le_trans (by gcongr; linarith) hd
  have hJ : (n - k + 1) * (p : ℝ) / (1 - p) - 1 - log ((n - k) * p) ≤ r := by
    refine le_trans ?_ hrate
    gcongr
    linarith
  have hexp : (n : ℝ) ^ (-(a * r)) ≤
      exp (-(k * ((n - k + 1) * p / (1 - p) - 1 - log ((n - k) * p)))) := by
    rw [rpow_def_of_pos hn0, exp_le_exp, mul_neg, neg_le_neg_iff]
    calc _ ≤ k * r := by gcongr
      _ ≤ a * log n * r := by gcongr
      _ = _ := by ring
  have hsqrt : √(k : ℝ) ≤ k := sqrt_le_self_iff.2 (.inr hk1')
  have hl₃ := hl.trans_le hl₁
  have hd0 : 0 < d := hl₃.trans_le hl₂
  have hden : exp 1 * ((n - k) * p) * k * √k ≤ exp 1 * d * (a * log n) ^ 2 := by
    calc _ ≤ exp 1 * d * k * k := by gcongr
      _ = exp 1 * d * (k : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  gcongr

/-- If `n p_n → c > 0`, then `p_n → 0`, the mean `(n - a log n) p_n` tends to `c`, and the rate in
`rpow_div_le_binomialRandom_real` tends to `I_c`. -/
private lemma tendsto_rate (hc : 0 < c) (hp : Tendsto (fun n ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (a : ℝ) :
    Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n - a * log n) * (p n : ℝ)) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ ↦ n * (p n : ℝ) / (1 - p n) - 1 - log ((n - a * log n) * p n)) atTop
        (𝓝 (c - 1 - log c)) := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp0 : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
    refine (hp.div_atTop hnat).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)
  have hlogp : Tendsto (fun n : ℕ ↦ (n - a * log n) * (p n : ℝ)) atTop (𝓝 c) := by
    have h₁ : Tendsto (fun n : ℕ ↦ log n / n) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
    have h₂ := hp.sub ((h₁.mul hp).const_mul a)
    rw [zero_mul, mul_zero, sub_zero] at h₂
    refine h₂.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp
  refine ⟨hp0, hlogp, ?_⟩
  have h := ((hp.div (hp0.const_sub 1) (by norm_num)).sub_const 1).sub (hlogp.log hc.ne')
  simpa using h

/-- **Components of logarithmic size are not too unlikely.** Let `n p_n → c > 0` and
`I_c = c - 1 - log c`. For every `a` and every `b > a I_c`, if `n` is large, then for every vertex
`v` and every `k ≤ a log n` the component of `v` in `G(n, p_n)` has at least `k` vertices with
probability at least `n ^ (-b)`. -/
theorem eventually_rpow_neg_le_binomialRandom_real_le_componentSize (hc : 0 < c)
    (hp : Tendsto (fun n ↦ n * (p n : ℝ)) atTop (𝓝 c)) (hb : a * (c - 1 - log c) < b) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ a * log n → ∀ v : Fin n,
      (n : ℝ) ^ (-b) ≤ G(Fin n, p n).real {G | k ≤ G.componentSize v} := by
  have hlogt : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hI : 0 ≤ c - 1 - log c := sub_nonneg.2 (log_le_sub_one_of_pos hc)
  rcases lt_or_ge a 0 with ha | ha
  · -- There is no `k ≤ a log n`.
    filter_upwards [hlogt.eventually_gt_atTop 0] with n hn k hk
    exact absurd (k.cast_nonneg.trans hk) (not_le.2 (mul_neg_of_neg_of_pos ha hn))
  have hb0 : 0 < b := (mul_nonneg ha hI).trans_lt hb
  -- Choose a rate `r > I_c` with `a r < b`.
  obtain ⟨r, hrb, hrI⟩ : ∃ r, a * r < b ∧ c - 1 - log c < r :=
    ((((continuous_const_mul a).continuousAt.eventually_lt_const hb).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi _))).exists
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨hp0, hlogp, hrate⟩ := tendsto_rate hc hp a
  -- The logarithmic factors are absorbed by a power of `n`.
  have hsmall : ∀ᶠ n : ℕ in atTop,
      exp 1 * (c + 1) * (a * log n) ^ 2 ≤ (n : ℝ) ^ (b - a * r) := by
    have h := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.2 hrb)).comp_tendsto hnat
      ).const_mul_left (exp 1 * (c + 1) * a ^ 2)
    filter_upwards [h.bound one_pos] with n hn
    simp only [Function.comp_apply, rpow_ofNat, norm_eq_abs, one_mul] at hn
    calc _ = exp 1 * (c + 1) * a ^ 2 * log n ^ 2 := by ring
      _ ≤ _ := (le_abs_self _).trans (hn.trans_eq (abs_of_nonneg (by positivity)))
  filter_upwards [eventually_gt_atTop 1, hp0.eventually_lt_const one_pos,
    hlogp.eventually_const_lt hc, hp.eventually_le_const (lt_add_one c),
    hrate.eventually_le_const hrI, hsmall] with n hn hpn hln hd hJ hs k hk v
  have hn0 : (0 : ℝ) < n := by exact_mod_cast one_pos.trans hn
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simpa using rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn.le) (neg_nonpos.2 hb0.le)
  refine le_trans ?_
    (rpow_div_le_binomialRandom_real (by omega) hk1 hk hpn (hI.trans hrI.le) hln hd hJ v)
  have hk0 : (0 : ℝ) < a * log n := lt_of_lt_of_le (by exact_mod_cast hk1) hk
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ (n : ℝ) ^ (-b) * (n : ℝ) ^ (b - a * r) := by gcongr
    _ = _ := by rw [← rpow_add hn0]; ring_nf

/-- **The expected number of vertices in components of logarithmic size.** Let `n p_n → c > 0` and
`I_c = c - 1 - log c`. For every `a` and every `b > a I_c`, if `n` is large, then for every
`k ≤ a log n` the expected number of vertices of `G(n, p_n)` in components with at least `k`
vertices is at least `n ^ (1 - b)`. For `a I_c < 1` one can take `b < 1`, and this lower bound tends
to infinity. -/
theorem eventually_rpow_le_integral_card_le_componentSize (hc : 0 < c)
    (hp : Tendsto (fun n ↦ n * (p n : ℝ)) atTop (𝓝 c)) (hb : a * (c - 1 - log c) < b) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ a * log n →
      (n : ℝ) ^ (1 - b) ≤ ∫ G, (#{v | k ≤ G.componentSize v} : ℝ) ∂G(Fin n, p n) := by
  filter_upwards [eventually_rpow_neg_le_binomialRandom_real_le_componentSize hc hp hb,
    eventually_gt_atTop 0] with n h hn k hk
  have hcard (G : SimpleGraph (Fin n)) : (#{v | k ≤ G.componentSize v} : ℝ) =
      ∑ v, {G : SimpleGraph (Fin n) | k ≤ G.componentSize v}.indicator 1 G := by
    simp [Set.indicator_apply]
  simp_rw [hcard]
  rw [integral_finsetSum_indicator_one _ _ fun _ _ ↦ .of_discrete]
  calc (n : ℝ) ^ (1 - b) = ∑ _v : Fin n, (n : ℝ) ^ (-b) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_eq_add_neg,
          rpow_add (by exact_mod_cast hn), rpow_one]
    _ ≤ _ := sum_le_sum fun v _ ↦ h k hk v

end Asymptotic

end SimpleGraph
