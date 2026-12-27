/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LogTime
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Approximation.Poisson.SizeBias
import TauCeti.Probability.Approximation.Poisson.Zero
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson approximation of the number of isolated vertices of `G(n, p)`

Let `W` be the number of isolated vertices of the binomial random graph `G(V, p)` on `n` vertices,
and let `λ = n (1 - p)^(n - 1)` be its mean. For every `n` and `p`, the law of `W` is within

  `2 (1 - e^(-λ)) ((1 - p)^(n - 1) + (n - 1) p (1 - p)^(n - 2))`

of the Poisson law with mean `λ` in total variation.

This is at most `15 (1 + n p) e^(-n p)`, so the approximation holds as soon as `n p` is large. Near
the threshold `p = log n / n` for connectivity, that is when `n p - log n` tends to a real number
`c`, the distance is `O(log n / n)` and `λ` tends to `e^(-c)`. So the number of isolated vertices is
asymptotically Poisson with mean `e^(-c)`, and the probability that there is none tends to
`exp(-e^(-c))`; for `n p = log n + c` the error of this last limit is at most
`5 e^(-c) (1 + log n + c)² / n`.

Let `Wˢ` be the number of isolated vertices after the edges at a fixed vertex `v` are erased. It is
a size-bias coupling of `W` (`SimpleGraph.integral_isolatedCount_mul`), so
`TauCeti.Probability.tvDist_le_of_sizeBias` bounds the distance by
`2 (1 - e^(-λ)) E|W + 1 - Wˢ|`. The difference `|W + 1 - Wˢ|` counts `v` if it is isolated and the
vertices whose only neighbour is `v`, and its mean
(`SimpleGraph.integral_abs_isolatedCount_add_one_sub`) is the last factor of the bound.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`, twice the total variation distance of Ross's survey.

## Main results

* `TauCeti.Probability.tvDist_isolatedCount_le`: the Poisson approximation;
* `TauCeti.Probability.abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_le`: the
  probability that `G(V, p)` has no isolated vertex is within half the bound of `e^(-λ)`;
* `TauCeti.Probability.tvDist_isolatedCount_le_mul_exp` and
  `TauCeti.Probability.abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_mul_exp_le`:
  bounds for both in terms of `n p`, with their cases `n p = log n + c`;
* `TauCeti.Probability.tendsto_tvDist_isolatedCount`: the Poisson approximation holds whenever
  `n p → ∞`;
* `TauCeti.Probability.isBigO_tvDist_isolatedCount`: the rate `log n / n` at the threshold;
* `TauCeti.Probability.tendsto_binomialRandom_real_setOf_isolatedCount_eq` and
  `TauCeti.Probability.tendsto_binomialRandom_real_setOf_forall_not_isIsolated`: the limit law at
  the threshold, and the limit of the probability of no isolated vertex.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Example 4.5, Corollary 4.12 and Proposition 4.13, pp. 45–46 of arXiv:1109.1880v1. There the
  bound has the factor `min(1, λ)` in place of `1 - e^(-λ)`.
* P. Erdős and A. Rényi, *On random graphs I*, Publ. Math. Debrecen 6 (1959), 290–297, for the
  threshold.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory unitInterval SimpleGraph
open scoped NNReal Nat Topology

namespace TauCeti.Probability

variable {V : Type*} [Fintype V] (p : I)

/-- **Poisson approximation of the number of isolated vertices of `G(n, p)`.** Let `W` be the
number of isolated vertices of `G(V, p)` on `n` vertices, and let `λ = n (1 - p)^(n - 1)`, the mean
of `W` (`SimpleGraph.integral_isolatedCount`). Then the law of `W` is within
`2 (1 - e^(-λ)) ((1 - p)^(n - 1) + (n - 1) p (1 - p)^(n - 2))` of the Poisson law with mean `λ`, in
`MeasureTheory.tvDist`, which on laws on `ℕ` is `∑ₖ |μ{k} - ν{k}|`. The exponents are natural
numbers, with truncated subtraction. -/
theorem tvDist_isolatedCount_le {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) :
    tvDist (G(V, p).map isolatedCount) (poissonMeasure lam) ≤
      2 * (1 - Real.exp (-lam)) * ((1 - p : ℝ) ^ (Fintype.card V - 1) +
        ((Fintype.card V : ℝ) - 1) * p * (1 - p) ^ (Fintype.card V - 2)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · -- Without vertices the count and its mean are `0`.
    obtain rfl : lam = 0 := NNReal.eq (by simpa using hlam)
    have h0 : (isolatedCount : SimpleGraph V → ℕ) = fun _ ↦ 0 :=
      funext fun G ↦ isolatedCount_eq_zero_iff.2 isEmptyElim
    simp [h0, poissonMeasure_zero]
  · have h := tvDist_le_of_sizeBias (P := G(V, p)) (W := isolatedCount)
      (Ws := fun G ↦ (G.deleteIncidenceSet v).isolatedCount) (r := lam)
      (measurable_of_finite _).aemeasurable
      (fun f _ ↦ by rw [hlam, integral_isolatedCount_mul p f v]) .of_finite
    rwa [integral_abs_isolatedCount_add_one_sub p v] at h

/-- **The probability of no isolated vertex.** With `λ = n (1 - p)^(n - 1)`, the probability that
`G(V, p)` on `n` vertices has no isolated vertex is within
`(1 - e^(-λ)) ((1 - p)^(n - 1) + (n - 1) p (1 - p)^(n - 2))` of `e^(-λ)`. -/
theorem abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_le {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) :
    |G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} - Real.exp (-lam)| ≤
      (1 - Real.exp (-lam)) * ((1 - p : ℝ) ^ (Fintype.card V - 1) +
        ((Fintype.card V : ℝ) - 1) * p * (1 - p) ^ (Fintype.card V - 2)) := by
  have h := abs_measureReal_eq_zero_sub_exp_le_tvDist_div_two (P := G(V, p)) (W := isolatedCount)
    (measurable_of_finite _).aemeasurable lam
  simp only [isolatedCount_eq_zero_iff] at h
  refine h.trans ?_
  linarith [tvDist_isolatedCount_le p hlam]

/-- The last factor of the bound of `tvDist_isolatedCount_le`, in terms of `n p`. -/
private theorem one_sub_pow_add_le_mul_exp (n : ℕ) :
    (1 - p : ℝ) ^ (n - 1) + ((n : ℝ) - 1) * p * (1 - p) ^ (n - 2) ≤
      (2.72 + 7.4 * (n * p)) * Real.exp (-(n * p)) := by
  have hp₀ : (0 : ℝ) ≤ p := unitInterval.nonneg p
  have hp₁ : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have h₁ : (1 - p : ℝ) ^ (n - 1) ≤ 2.72 * Real.exp (-(n * p)) :=
    (Real.one_sub_pow_sub_le_exp_mul_exp_neg hp₀ hp₁ n 1).trans <| by
      gcongr
      exact (Real.exp_le_exp.2 (by simpa using hp₁)).trans he
  have h₂ : (1 - p : ℝ) ^ (n - 2) ≤ 7.4 * Real.exp (-(n * p)) :=
    (Real.one_sub_pow_sub_le_exp_mul_exp_neg hp₀ hp₁ n 2).trans <| by
      gcongr
      calc Real.exp ((2 : ℕ) * p) ≤ Real.exp 1 ^ 2 := by
            rw [← Real.exp_natCast_mul]
            gcongr
        _ ≤ 2.72 ^ 2 := by gcongr
        _ ≤ 7.4 := by norm_num
  calc
    _ ≤ 2.72 * Real.exp (-(n * p)) + n * p * (7.4 * Real.exp (-(n * p))) := by
      gcongr
      linarith
    _ = _ := by ring

/-- The mean `n (1 - p)^(n - 1)` of the number of isolated vertices is close to `n e^(-n p)`. -/
private theorem abs_mul_one_sub_pow_sub_mul_exp_le (n : ℕ) :
    |n * (1 - p : ℝ) ^ (n - 1) - n * Real.exp (-(n * p))| ≤
      (2 * (n * p) + (n * p) ^ 2) * Real.exp (-(n * p)) := by
  have hp₀ : (0 : ℝ) ≤ p := unitInterval.nonneg p
  have hp₁ : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hexp : Real.exp p ≤ 1 + 2 * p := by
    have h := Real.abs_exp_sub_one_le (x := p) (by rwa [abs_of_nonneg hp₀])
    rw [abs_of_nonneg hp₀] at h
    linarith [le_abs_self (Real.exp p - 1)]
  have hup : (1 - p : ℝ) ^ (n - 1) ≤ (1 + 2 * p) * Real.exp (-(n * p)) :=
    (Real.one_sub_pow_sub_le_exp_mul_exp_neg hp₀ hp₁ n 1).trans <| by
      gcongr
      simpa using hexp
  have hlow : (1 - n * (p : ℝ) ^ 2) * Real.exp (-(n * p)) ≤ (1 - p : ℝ) ^ (n - 1) :=
    (Real.one_sub_mul_sq_mul_exp_neg_le_one_sub_pow hp₁ n).trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le n 1))
  have hup' := mul_le_mul_of_nonneg_left hup hn
  have hlow' := mul_le_mul_of_nonneg_left hlow hn
  have h₁ : 0 ≤ (n * p : ℝ) * Real.exp (-(n * p)) := by positivity
  have h₂ : 0 ≤ (n * p : ℝ) ^ 2 * Real.exp (-(n * p)) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **Poisson approximation of the number of isolated vertices, in terms of `n p`.** The law of the
number of isolated vertices of `G(V, p)` on `n` vertices is within `15 (1 + n p) e^(-n p)` of the
Poisson law with the same mean `n (1 - p)^(n - 1)`. -/
theorem tvDist_isolatedCount_le_mul_exp {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) :
    tvDist (G(V, p).map isolatedCount) (poissonMeasure lam) ≤
      15 * (1 + Fintype.card V * p) * Real.exp (-(Fintype.card V * p)) := by
  have hx : (0 : ℝ) ≤ Fintype.card V * p := mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p)
  have hlam₀ : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  calc
    _ ≤ _ := tvDist_isolatedCount_le p hlam
    _ ≤ 2 * (1 - Real.exp (-lam)) *
        ((2.72 + 7.4 * (Fintype.card V * p)) * Real.exp (-(Fintype.card V * p))) := by
      gcongr
      exact one_sub_pow_add_le_mul_exp p _
    _ ≤ 2 * 1 * ((2.72 + 7.4 * (Fintype.card V * p)) * Real.exp (-(Fintype.card V * p))) := by
      gcongr
      linarith [Real.exp_nonneg (-(lam : ℝ))]
    _ = (5.44 + 14.8 * (Fintype.card V * p)) * Real.exp (-(Fintype.card V * p)) := by ring
    _ ≤ _ := by
      gcongr
      linarith

/-- **The probability of no isolated vertex, in terms of `n p`.** The probability that `G(V, p)` on
`n` vertices has no isolated vertex is within `5 (1 + n p)² e^(-n p)` of `exp(-n e^(-n p))`. -/
theorem abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_mul_exp_le :
    |G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} -
        Real.exp (-(Fintype.card V * Real.exp (-(Fintype.card V * p))))| ≤
      5 * (1 + Fintype.card V * p) ^ 2 * Real.exp (-(Fintype.card V * p)) := by
  have hq : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 (unitInterval.le_one p)
  set n := Fintype.card V
  have hx : (0 : ℝ) ≤ n * p := mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p)
  lift (n * (1 - p : ℝ) ^ (n - 1)) to ℝ≥0 using by positivity with lam hlam
  have h₁ := abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_le (V := V) p hlam
  have hsum := one_sub_pow_add_le_mul_exp p n
  have hnonneg : 0 ≤ (2.72 + 7.4 * (n * p : ℝ)) * Real.exp (-(n * p)) := by positivity
  have h₂ : |Real.exp (-lam) - Real.exp (-(n * Real.exp (-(n * p))))| ≤
      (2 * (n * p) + (n * p) ^ 2) * Real.exp (-(n * p)) := by
    refine (Real.abs_exp_sub_exp_le (by simp) (neg_nonpos.2 (by positivity))).trans ?_
    rw [Real.exp_zero, one_mul, neg_sub_neg, abs_sub_comm, hlam]
    exact abs_mul_one_sub_pow_sub_mul_exp_le p n
  have h₃ : (1 - Real.exp (-lam)) * ((1 - p : ℝ) ^ (n - 1) +
      ((n : ℝ) - 1) * p * (1 - p) ^ (n - 2)) ≤
        (2.72 + 7.4 * (n * p)) * Real.exp (-(n * p)) :=
    (mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 (Real.exp_le_one_iff.2 (by simp)))).trans
      (mul_le_of_le_one_left hnonneg (by linarith [Real.exp_nonneg (-(lam : ℝ))]))
  calc
    _ ≤ _ := abs_sub_le _ (Real.exp (-lam)) _
    _ ≤ (2.72 + 7.4 * (n * p)) * Real.exp (-(n * p)) +
        (2 * (n * p) + (n * p) ^ 2) * Real.exp (-(n * p)) := add_le_add (h₁.trans h₃) h₂
    _ ≤ _ := by
      rw [← add_mul]
      gcongr
      nlinarith

section Threshold

/-- `e^(-n p)` for `n p = log n + c`. -/
private theorem exp_neg_eq_exp_neg_div {n : ℕ} (hn : n ≠ 0) {x c : ℝ} (h : x = Real.log n + c) :
    Real.exp (-x) = Real.exp (-c) / n := by
  rw [h, neg_add_rev, Real.exp_add, Real.exp_neg (Real.log n),
    Real.exp_log (by positivity), div_eq_mul_inv]

/-- The function `(1 + x) e^(-x)` decreases for `x ≥ 0`. -/
private theorem one_add_mul_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 + y) * Real.exp (-y) ≤ (1 + x) * Real.exp (-x) := by
  have h : 1 + y ≤ (1 + x) * Real.exp (y - x) := by
    nlinarith [Real.add_one_le_exp (y - x)]
  calc
    _ ≤ (1 + x) * Real.exp (y - x) * Real.exp (-y) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- The Poisson approximation of the number of isolated vertices of `G(V, p)` on `n` vertices for
`n p = log n + c`: the distance is at most `15 e^(-c) (1 + log n + c) / n`. -/
theorem tvDist_isolatedCount_le_of_card_mul_eq_log_add {c : ℝ} {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1))
    (h : (Fintype.card V : ℝ) * p = Real.log (Fintype.card V) + c) :
    tvDist (G(V, p).map isolatedCount) (poissonMeasure lam) ≤
      15 * Real.exp (-c) * (1 + Real.log (Fintype.card V) + c) / Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · -- Without vertices the count and its mean are `0`.
    obtain rfl : lam = 0 := NNReal.eq (by simpa using hlam)
    simpa using tvDist_isolatedCount_le p hlam
  refine (tvDist_isolatedCount_le_mul_exp p hlam).trans_eq ?_
  rw [exp_neg_eq_exp_neg_div Fintype.card_ne_zero h, h]
  ring

/-- For `n p = log n + c`, the probability that `G(V, p)` on `n` vertices has no isolated vertex is
within `5 e^(-c) (1 + log n + c)² / n` of `exp(-e^(-c))`. -/
theorem abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_exp_neg_le [Nonempty V]
    {c : ℝ} (h : (Fintype.card V : ℝ) * p = Real.log (Fintype.card V) + c) :
    |G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} - Real.exp (-Real.exp (-c))| ≤
      5 * Real.exp (-c) * (1 + Real.log (Fintype.card V) + c) ^ 2 / Fintype.card V := by
  have hmain :=
    abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_mul_exp_le (V := V) p
  rw [exp_neg_eq_exp_neg_div Fintype.card_ne_zero h,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), h] at hmain
  refine hmain.trans_eq ?_
  ring

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}

/-- **The number of isolated vertices is asymptotically Poisson when `n p → ∞`.** Along any family
of binomial random graphs for which `n p` tends to infinity, the total variation distance between
the law of the number of isolated vertices and the Poisson law with the same mean tends to `0`. The
means need not converge. -/
theorem tendsto_tvDist_isolatedCount {lam : ι → ℝ≥0}
    (hlam : ∀ i, (lam i : ℝ) =
      Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1))
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l atTop) :
    Tendsto (fun i ↦ tvDist (G(V i, p i).map isolatedCount) (poissonMeasure (lam i))) l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ tvDist_nonneg)
    (fun i ↦ tvDist_isolatedCount_le_mul_exp (p i) (hlam i)) ?_
  have h₀ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h
  convert (h₀.add h₁).const_mul 15 using 2
  · simp only [Function.comp_apply]
    ring
  · simp

variable {c : ℝ}

/-- At the threshold, `n p` tends to infinity. -/
private theorem tendsto_card_mul_atTop (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - Real.log (Fintype.card (V i))) l
      (𝓝 c)) : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l atTop := by
  simpa using h.add_atTop (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hV))

/-- **The rate of the Poisson approximation at the threshold for connectivity.** If `n → ∞` and
`n p - log n` is bounded below, for instance because it converges, then the law of the number of
isolated vertices of `G(V, p)` on `n` vertices is within `O(log n / n)` of the Poisson law with the
same mean. -/
theorem isBigO_tvDist_isolatedCount {lam : ι → ℝ≥0}
    (hlam : ∀ i, (lam i : ℝ) =
      Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1))
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : l.IsBoundedUnder (· ≥ ·) fun i ↦
      (Fintype.card (V i) : ℝ) * p i - Real.log (Fintype.card (V i))) :
    (fun i ↦ tvDist (G(V i, p i).map isolatedCount) (poissonMeasure (lam i))) =O[l]
      fun i ↦ Real.log (Fintype.card (V i)) / Fintype.card (V i) := by
  obtain ⟨b, hb⟩ := h.eventually_ge
  have hlog : Tendsto (fun i ↦ Real.log (Fintype.card (V i))) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hV)
  refine .of_bound (15 * (2 * Real.exp (-b))) ?_
  filter_upwards [hV.eventually_ge_atTop 1, hlog.eventually_ge_atTop (max 1 (max (-b) (b + 1))),
    hb] with i hn hL hi
  obtain ⟨hL₁, hL₂, hL₃⟩ := by simpa only [max_le_iff] using hL
  set n := Fintype.card (V i)
  rw [Real.norm_of_nonneg tvDist_nonneg, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 15 * (1 + (n : ℝ) * p i) * Real.exp (-(n * p i)) :=
      tvDist_isolatedCount_le_mul_exp (p i) (hlam i)
    _ ≤ 15 * ((1 + (Real.log n + b)) * Real.exp (-(Real.log n + b))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_add_mul_exp_neg_le (by linarith) (by linarith))
        (by norm_num)
    _ ≤ 15 * (2 * Real.log n * (Real.exp (-b) / n)) := by
      rw [exp_neg_eq_exp_neg_div (Nat.one_le_iff_ne_zero.1 hn) rfl]
      gcongr
      linarith
    _ = _ := by ring

/-- **The number of isolated vertices at the threshold for connectivity.** If `n → ∞` and
`n p - log n → c`, then the number of isolated vertices of `G(V, p)` on `n` vertices takes each
value `j` with probability tending to the mass `exp(-e^(-c)) (e^(-c))^j / j!` that the Poisson law
with mean `e^(-c)` gives to `j`. -/
theorem tendsto_binomialRandom_real_setOf_isolatedCount_eq
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - Real.log (Fintype.card (V i))) l
      (𝓝 c)) (j : ℕ) :
    Tendsto (fun i ↦ G(V i, p i).real {G | G.isolatedCount = j}) l
      (𝓝 (Real.exp (-Real.exp (-c)) * Real.exp (-c) ^ j / j !)) := by
  have hx := tendsto_card_mul_atTop hV h
  let lam (i : ι) : ℝ≥0 :=
    ⟨Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1),
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 (unitInterval.le_one (p i))) _)⟩
  -- The means tend to `e^(-c)`, since they are close to `n e^(-n p)`.
  have hmean : Tendsto (fun i ↦ (lam i : ℝ)) l (𝓝 (Real.exp (-c))) := by
    have h₁ : Tendsto (fun i ↦ Fintype.card (V i) * Real.exp (-(Fintype.card (V i) * p i))) l
        (𝓝 (Real.exp (-c))) := by
      refine h.neg.rexp.congr' ?_
      filter_upwards [hV.eventually_ne_atTop 0] with i hi
      rw [exp_neg_eq_exp_neg_div (x := Fintype.card (V i) * p i) hi (add_sub_cancel _ _).symm,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hi)]
    refine (tendsto_iff_of_dist ?_).2 h₁
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun i ↦ abs_mul_one_sub_pow_sub_mul_exp_le (p i) (Fintype.card (V i))) ?_
    have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
    have h₃ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx
    convert (h₂.const_mul 2).add h₃ using 2
    · simp only [Function.comp_apply]
      ring
    · simp
  have hmass : Tendsto (fun i ↦ (poissonMeasure (lam i)).real {j}) l
      (𝓝 (Real.exp (-Real.exp (-c)) * Real.exp (-c) ^ j / j !)) := by
    simp only [poissonMeasure_real_singleton]
    exact (hmean.neg.rexp.mul (hmean.pow j)).div_const _
  refine (tendsto_iff_of_dist ?_).2 hmass
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_)
    (tendsto_tvDist_isolatedCount (lam := lam) (fun _ ↦ rfl) hx)
  have hj := abs_measureReal_sub_le_tvDist (μ := G(V i, p i).map isolatedCount)
    (ν := poissonMeasure (lam i)) (measurableSet_singleton j)
  rwa [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton j)] at hj

/-- **The probability of no isolated vertex at the threshold for connectivity.** If `n → ∞` and
`n p - log n → c`, then the probability that `G(V, p)` on `n` vertices has no isolated vertex tends
to `exp(-e^(-c))`. -/
theorem tendsto_binomialRandom_real_setOf_forall_not_isIsolated
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - Real.log (Fintype.card (V i))) l
      (𝓝 c)) :
    Tendsto (fun i ↦ G(V i, p i).real {G | ∀ v, ¬ G.IsIsolated v}) l
      (𝓝 (Real.exp (-Real.exp (-c)))) := by
  simpa [isolatedCount_eq_zero_iff] using tendsto_binomialRandom_real_setOf_isolatedCount_eq hV h 0

/-- At the time `(log n + c) / n`, the probability that the binomial random graph on `n` vertices
has no isolated vertex differs from `exp(-e^(-c))` by `O((log n)² / n)`. -/
theorem isBigO_binomialRandom_logTime_real_setOf_forall_not_isIsolated_sub (c : ℝ) :
    (fun n : ℕ ↦ G(Fin n, RandomGraph.logTime 1 c n).real {G | ∀ v, ¬ G.IsIsolated v} -
        Real.exp (-Real.exp (-c))) =O[atTop] fun n : ℕ ↦ Real.log n ^ 2 / n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine .of_bound (5 * Real.exp (-c) * 3 ^ 2) ?_
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop (max 1 |c|),
    RandomGraph.eventually_natCast_mul_logTime one_pos c] with n hn hL h
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.1 hn⟩
  have hL₁ := (le_max_left _ _).trans hL
  have hc := abs_le.1 ((le_max_right _ _).trans hL)
  have hmain := abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_exp_neg_le
    (V := Fin n) (RandomGraph.logTime 1 c n) (c := c) (by simpa using h)
  rw [Fintype.card_fin] at hmain
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ _ := hmain
    _ ≤ 5 * Real.exp (-c) * (3 * Real.log n) ^ 2 / n := by
      gcongr <;> linarith
    _ = _ := by ring

end Threshold

end TauCeti.Probability
