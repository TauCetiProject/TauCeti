/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Unimodality
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Analysis.SpecialFunctions.Log.ScaledExp
import TauCeti.Analysis.SpecificLimits.Log.Threshold
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Approximation.Poisson.SizeBias
import TauCeti.Probability.Approximation.Poisson.Zero
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Threshold
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.TotalVariation

/-!
# Poisson approximation of the number of isolated vertices of `G(n, p)`

Let `W` be the number of isolated vertices of the binomial random graph `G(V, p)` on `n` vertices,
and let `λ = n (1 - p)^(n - 1)` be its mean. For every `n` and `p`, the law of `W` is within

  `2 (1 - e^(-λ)) ((1 - p)^(n - 1) + (n - 1) p (1 - p)^(n - 2))`

of the Poisson law with mean `λ` in total variation.

This is at most `15 (1 + n p) e^(-n p)`, so the approximation holds as soon as `n p` is large. Near
the threshold `p = log n / n` for connectivity, that is when `n p - log n` tends to a real number
`c`, the distance is `O(log n / n)` and `λ` tends to `e^(-c)`
(`SimpleGraph.tendsto_integral_isolatedCount_nhds_exp_neg`). So the number of isolated vertices is
asymptotically Poisson with mean `e^(-c)`, and the probability that there is none tends to
`exp(-e^(-c))`.

For `n p = log n + c` the errors of these limits are at most `10 e^(-c) (1 + log n + c)² / n` in
total variation and half of that for the probability of no isolated vertex. The power of `log n` is
right: replacing `λ` by its limit costs a factor `log n`. Indeed `e^(-c) - λ` is asymptotic to
`e^(-c) (log n)² / (2 n)`, which is more than the distance `O(log n / n)` to the Poisson law with
mean `λ`. So the distance to the limit law is of exact order `(log n)² / n`, and the probability of
no isolated vertex exceeds its limit by asymptotically `exp(-e^(-c)) e^(-c) (log n)² / (2 n)`.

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
* `TauCeti.Probability.tendsto_tvDist_isolatedCount_of_tendsto_sub_log`,
  `TauCeti.Probability.tendsto_binomialRandom_real_setOf_isolatedCount_eq` and
  `TauCeti.Probability.tendsto_binomialRandom_real_setOf_forall_not_isIsolated`: the limit law at
  the threshold, in total variation and for point masses, and the limit of the probability of no
  isolated vertex;
* `TauCeti.Probability.tvDist_isolatedCount_le_of_eq_mul_exp_neg` and
  `TauCeti.Probability.tvDist_isolatedCount_le_of_eq_exp_neg`: explicit bounds on the distance to
  the Poisson laws with means `n e^(-n p)` and, if `n p = log n + c`, `e^(-c)`;
* `TauCeti.Probability.isTheta_tvDist_isolatedCount` and
  `TauCeti.Probability.isTheta_tvDist_isolatedCount_of_eq_exp_neg`: at the threshold these distances
  are of exact order `(log n)² / n`;
* `TauCeti.Probability.isEquivalent_binomialRandom_real_setOf_forall_not_isIsolated_sub`: the
  asymptotics of the difference between the probability of no isolated vertex and
  `exp(-n e^(-n p))`, restated for the limit `exp(-e^(-c))` in `..._sub_exp_neg_exp_neg` when
  `n p = log n + c`.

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

/-- The probability of no isolated vertex differs from `e^(-r)`, the mass at `0` of the Poisson law
with mean `r`, by at most half the distance between this law and the law of the number of isolated
vertices. -/
private theorem abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_le_tvDist (r : ℝ≥0) :
    |G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} - Real.exp (-r)| ≤
      tvDist (G(V, p).map isolatedCount) (poissonMeasure r) / 2 := by
  simpa only [isolatedCount_eq_zero_iff] using abs_measureReal_eq_zero_sub_exp_le_tvDist_div_two
    (P := G(V, p)) (W := isolatedCount) (measurable_of_finite _).aemeasurable r

/-- **The probability of no isolated vertex.** With `λ = n (1 - p)^(n - 1)`, the probability that
`G(V, p)` on `n` vertices has no isolated vertex is within
`(1 - e^(-λ)) ((1 - p)^(n - 1) + (n - 1) p (1 - p)^(n - 2))` of `e^(-λ)`. -/
theorem abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_le {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) :
    |G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} - Real.exp (-lam)| ≤
      (1 - Real.exp (-lam)) * ((1 - p : ℝ) ^ (Fintype.card V - 1) +
        ((Fintype.card V : ℝ) - 1) * p * (1 - p) ^ (Fintype.card V - 2)) := by
  refine (abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_le_tvDist p lam).trans ?_
  linarith [tvDist_isolatedCount_le p hlam]

/-- The last factor of the bound of `tvDist_isolatedCount_le`, in terms of `n p`. -/
private theorem one_sub_pow_add_le_mul_exp (n : ℕ) :
    (1 - p : ℝ) ^ (n - 1) + ((n : ℝ) - 1) * p * (1 - p) ^ (n - 2) ≤
      (2.72 + 7.4 * (n * p)) * Real.exp (-(n * p)) := by
  have hp₀ : (0 : ℝ) ≤ p := unitInterval.nonneg p
  have hp₁ : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  refine (Real.one_sub_pow_add_mul_one_sub_pow_le_mul_exp_neg hp₀ hp₁ n).trans ?_
  gcongr
  · exact (Real.exp_le_exp.2 hp₁).trans he
  · exact (Real.exp_le_pow_of_exp_one_le (n := 2) he (by push_cast; linarith)).trans (by norm_num)

/-- The bound of `tvDist_isolatedCount_le` in terms of `n p`, before the constants are rounded. -/
private theorem tvDist_isolatedCount_le_two_mul {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) :
    tvDist (G(V, p).map isolatedCount) (poissonMeasure lam) ≤
      2 * ((2.72 + 7.4 * (Fintype.card V * p)) * Real.exp (-(Fintype.card V * p))) := by
  have hx : (0 : ℝ) ≤ Fintype.card V * p := mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p)
  calc
    _ ≤ _ := tvDist_isolatedCount_le p hlam
    _ ≤ 2 * (1 - Real.exp (-lam)) *
        ((2.72 + 7.4 * (Fintype.card V * p)) * Real.exp (-(Fintype.card V * p))) := by
      gcongr
      · linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 lam.coe_nonneg)]
      · exact one_sub_pow_add_le_mul_exp p _
    _ ≤ _ := by
      gcongr
      linarith [Real.exp_nonneg (-(lam : ℝ))]

/-- **Poisson approximation of the number of isolated vertices, in terms of `n p`.** The law of the
number of isolated vertices of `G(V, p)` on `n` vertices is within `15 (1 + n p) e^(-n p)` of the
Poisson law with the same mean `n (1 - p)^(n - 1)`. -/
theorem tvDist_isolatedCount_le_mul_exp {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) :
    tvDist (G(V, p).map isolatedCount) (poissonMeasure lam) ≤
      15 * (1 + Fintype.card V * p) * Real.exp (-(Fintype.card V * p)) := by
  have hx : (0 : ℝ) ≤ Fintype.card V * p := mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p)
  calc
    _ ≤ _ := tvDist_isolatedCount_le_two_mul p hlam
    _ = (5.44 + 14.8 * (Fintype.card V * p)) * Real.exp (-(Fintype.card V * p)) := by ring
    _ ≤ _ := by
      gcongr
      linarith

/-- The mean `n (1 - p)^(n - 1)` of the number of isolated vertices, as a nonnegative real. -/
private theorem exists_nnreal_eq_card_mul_one_sub_pow (V : Type*) [Fintype V] (p : I) :
    ∃ r : ℝ≥0, (r : ℝ) = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) :=
  ⟨⟨_, mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 (unitInterval.le_one p)) _)⟩, rfl⟩

/-- **Poisson approximation of the number of isolated vertices, with mean `n e^(-n p)`.** The law of
the number of isolated vertices of `G(V, p)` on `n` vertices is within `10 (1 + n p)² e^(-n p)` of
the Poisson law with mean `n e^(-n p)`. This mean is not the mean `n (1 - p)^(n - 1)` of the count,
which costs one more factor `1 + n p` than in `tvDist_isolatedCount_le_mul_exp`. -/
theorem tvDist_isolatedCount_le_of_eq_mul_exp_neg {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Fintype.card V * Real.exp (-(Fintype.card V * p))) :
    tvDist (G(V, p).map isolatedCount) (poissonMeasure lam) ≤
      10 * (1 + Fintype.card V * p) ^ 2 * Real.exp (-(Fintype.card V * p)) := by
  set n := Fintype.card V
  have hx : (0 : ℝ) ≤ n * p := mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p)
  -- Compare with the Poisson law of mean `r = n (1 - p)^(n - 1)`, the mean of the count.
  obtain ⟨r, hr⟩ := exists_nnreal_eq_card_mul_one_sub_pow V p
  have h₂ : tvDist (poissonMeasure r) (poissonMeasure lam) ≤
      2 * ((2 * (n * p) + (n * p) ^ 2) * Real.exp (-(n * p))) := by
    refine (tvDist_poissonMeasure_le r lam).trans ?_
    gcongr
    refine (sub_le_comm.1 (Real.one_sub_le_exp_neg _)).trans ?_
    rw [hr, hlam]
    exact Real.abs_mul_one_sub_pow_sub_mul_exp_neg_le (unitInterval.nonneg p)
      (unitInterval.le_one p) n
  calc
    _ ≤ _ := tvDist_triangle _ (poissonMeasure r) _
    _ ≤ _ := add_le_add (tvDist_isolatedCount_le_two_mul p hr) h₂
    _ = (5.44 + 18.8 * (n * p) + 2 * (n * p) ^ 2) * Real.exp (-(n * p)) := by ring
    _ ≤ _ := by
      gcongr
      nlinarith

/-- **The probability of no isolated vertex, in terms of `n p`.** The probability that `G(V, p)` on
`n` vertices has no isolated vertex is within `5 (1 + n p)² e^(-n p)` of `exp(-n e^(-n p))`. -/
theorem abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_mul_exp_le :
    |G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} -
        Real.exp (-(Fintype.card V * Real.exp (-(Fintype.card V * p))))| ≤
      5 * (1 + Fintype.card V * p) ^ 2 * Real.exp (-(Fintype.card V * p)) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ) = Fintype.card V * Real.exp (-(Fintype.card V * p)) :=
    ⟨⟨_, by positivity⟩, rfl⟩
  rw [← hr]
  refine (abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_le_tvDist p r).trans ?_
  linarith [tvDist_isolatedCount_le_of_eq_mul_exp_neg p hr]

section Threshold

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
  rw [h, Real.exp_neg_log_add (Nat.cast_pos.2 Fintype.card_pos)]
  ring

/-- **Poisson approximation of the number of isolated vertices at the threshold for connectivity.**
For `n p = log n + c`, the law of the number of isolated vertices of `G(V, p)` on `n` vertices is
within `10 e^(-c) (1 + log n + c)² / n` of the Poisson law with mean `e^(-c)`, which does not depend
on `n`. -/
theorem tvDist_isolatedCount_le_of_eq_exp_neg [Nonempty V] {c : ℝ} {lam : ℝ≥0}
    (hlam : (lam : ℝ) = Real.exp (-c))
    (h : (Fintype.card V : ℝ) * p = Real.log (Fintype.card V) + c) :
    tvDist (G(V, p).map isolatedCount) (poissonMeasure lam) ≤
      10 * Real.exp (-c) * (1 + Real.log (Fintype.card V) + c) ^ 2 / Fintype.card V := by
  have hexp := Real.exp_neg_log_add (Nat.cast_pos.2 (Fintype.card_pos (α := V))) c
  refine (tvDist_isolatedCount_le_of_eq_mul_exp_neg p ?_).trans_eq ?_
  · rw [h, hexp, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), hlam]
  · rw [h, hexp]
    ring

/-- For `n p = log n + c`, the probability that `G(V, p)` on `n` vertices has no isolated vertex is
within `5 e^(-c) (1 + log n + c)² / n` of `exp(-e^(-c))`. -/
theorem abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_exp_neg_le [Nonempty V]
    {c : ℝ} (h : (Fintype.card V : ℝ) * p = Real.log (Fintype.card V) + c) :
    |G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} - Real.exp (-Real.exp (-c))| ≤
      5 * Real.exp (-c) * (1 + Real.log (Fintype.card V) + c) ^ 2 / Fintype.card V := by
  have hmain :=
    abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_mul_exp_le (V := V) p
  rw [h, Real.exp_neg_log_add (Nat.cast_pos.2 Fintype.card_pos),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at hmain
  refine hmain.trans_eq ?_
  ring

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}

/-- **The number of isolated vertices is asymptotically Poisson when `n p → ∞`.** Along any family
of binomial random graphs for which `n p` tends to infinity, the total variation distance between
the law of the number of isolated vertices and the Poisson law with the same mean tends to `0`. The
means need not converge. -/
theorem tendsto_tvDist_isolatedCount {lam : ι → ℝ≥0}
    (hlam : ∀ᶠ i in l, (lam i : ℝ) =
      Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1))
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l atTop) :
    Tendsto (fun i ↦ tvDist (G(V i, p i).map isolatedCount) (poissonMeasure (lam i))) l (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ tvDist_nonneg)
    (hlam.mono fun i hi ↦ tvDist_isolatedCount_le_mul_exp (p i) hi) ?_
  simpa [Function.comp_def, add_comm, mul_assoc] using
    ((tendsto_mul_add_mul_exp_neg_mul_atTop_nhds_zero one_pos 1 1).comp h).const_mul 15

variable {c : ℝ}

/-- **The rate of the Poisson approximation at the threshold for connectivity.** If `n → ∞` and
`n p - log n` is bounded below, for instance because it converges, then the law of the number of
isolated vertices of `G(V, p)` on `n` vertices is within `O(log n / n)` of the Poisson law with the
same mean. -/
theorem isBigO_tvDist_isolatedCount {lam : ι → ℝ≥0}
    (hlam : ∀ᶠ i in l, (lam i : ℝ) =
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
    hb, hlam] with i hn hL hi hlami
  obtain ⟨hL₁, hL₂, hL₃⟩ := by simpa only [max_le_iff] using hL
  set n := Fintype.card (V i)
  rw [Real.norm_of_nonneg tvDist_nonneg, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 15 * (1 + (n : ℝ) * p i) * Real.exp (-(n * p i)) :=
      tvDist_isolatedCount_le_mul_exp (p i) hlami
    _ ≤ 15 * ((1 + (Real.log n + b)) * Real.exp (-(Real.log n + b))) := by
      -- The function `(1 + x) e^(-x)` decreases for `x ≥ 0`.
      have hanti := strictAntiOn_mul_exp_one_sub.antitoneOn
        (show 1 + (Real.log n + b) ∈ Set.Ici 1 by rw [Set.mem_Ici]; linarith)
        (show 1 + (n : ℝ) * p i ∈ Set.Ici 1 by rw [Set.mem_Ici]; linarith) (by linarith)
      simp only [sub_add_cancel_left] at hanti
      rw [mul_assoc]
      gcongr
    _ ≤ 15 * (2 * Real.log n * (Real.exp (-b) / n)) := by
      rw [Real.exp_neg_log_add (Nat.cast_pos.2 hn)]
      gcongr
      linarith
    _ = _ := by ring

/-- **The Poisson limit of the number of isolated vertices at the threshold for connectivity.** If
`n → ∞` and `n p - log n → c`, then the law of the number of isolated vertices of `G(V, p)` on `n`
vertices converges in total variation to the Poisson law with mean `e^(-c)`. -/
theorem tendsto_tvDist_isolatedCount_of_tendsto_sub_log
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - Real.log (Fintype.card (V i))) l
      (𝓝 c)) {lam : ℝ≥0} (hlam : (lam : ℝ) = Real.exp (-c)) :
    Tendsto (fun i ↦ tvDist (G(V i, p i).map isolatedCount) (poissonMeasure lam)) l (𝓝 0) := by
  have hx : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l atTop :=
    Real.tendsto_atTop_of_isBoundedUnder_sub_log (tendsto_natCast_atTop_atTop.comp hV)
      h.isBoundedUnder_ge
  -- Compare with the Poisson law of mean `r = n (1 - p)^(n - 1)`, the mean of the count.
  choose r hr using fun i ↦ exists_nnreal_eq_card_mul_one_sub_pow (V i) (p i)
  have hmean : Tendsto r l (𝓝 lam) := by
    rw [← NNReal.tendsto_coe, hlam]
    simpa only [hr, integral_isolatedCount] using
      tendsto_integral_isolatedCount_nhds_exp_neg hV h
  have hsum := (tendsto_tvDist_isolatedCount (.of_forall hr) hx).add
    (tendsto_tvDist_poissonMeasure hmean)
  rw [add_zero] at hsum
  exact squeeze_zero (fun _ ↦ tvDist_nonneg)
    (fun i ↦ tvDist_triangle _ (poissonMeasure (r i)) _) hsum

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
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ≥0, (lam : ℝ) = Real.exp (-c) := ⟨⟨_, Real.exp_nonneg _⟩, rfl⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_)
    (tendsto_tvDist_isolatedCount_of_tendsto_sub_log hV h hlam)
  have hj := abs_measureReal_sub_le_tvDist (μ := G(V i, p i).map isolatedCount)
    (ν := poissonMeasure lam) (measurableSet_singleton j)
  rwa [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton j),
    poissonMeasure_real_singleton, hlam, ← Real.dist_eq] at hj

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

/-- The error term of the probability of no isolated vertex has the order of `(log x)² / x`. -/
private theorem isBigO_log_sq_div (x : ι → ℝ) (c : ℝ) :
    (fun i ↦ Real.log (x i) ^ 2 / x i) =O[l] fun i ↦
      Real.exp (-Real.exp (-c)) * (Real.exp (-c) * (Real.log (x i) ^ 2 / (2 * x i))) := by
  refine (isBigO_const_mul_self (2 * Real.exp c * Real.exp (Real.exp (-c))) _ l).congr_left
    fun i ↦ ?_
  simp only [Real.exp_neg]
  field

/-- **The error of the Poisson approximation to the probability of no isolated vertex.** If
`n → ∞` and `n p - log n → c`, then the probability that `G(V, p)` on `n` vertices has no isolated
vertex exceeds `exp(-n e^(-n p))`, the mass at `0` of the Poisson law with mean `n e^(-n p)`, by
asymptotically `exp(-e^(-c)) e^(-c) (log n)² / (2 n)`. The mean varies with `n` and `p`; the error
of the limit `exp(-e^(-c))` itself is
`isEquivalent_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_exp_neg`. -/
theorem isEquivalent_binomialRandom_real_setOf_forall_not_isIsolated_sub
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - Real.log (Fintype.card (V i))) l
      (𝓝 c)) :
    (fun i ↦ G(V i, p i).real {G | ∀ v, ¬ G.IsIsolated v} -
        Real.exp (-(Fintype.card (V i) * Real.exp (-(Fintype.card (V i) * p i))))) ~[l]
      fun i ↦ Real.exp (-Real.exp (-c)) *
        (Real.exp (-c) * (Real.log (Fintype.card (V i)) ^ 2 / (2 * Fintype.card (V i)))) := by
  have hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hV
  -- Compare with `e^(-r)`, where `r = n (1 - p)^(n - 1)` is the mean of the count.
  choose r hr using fun i ↦ exists_nnreal_eq_card_mul_one_sub_pow (V i) (p i)
  have hdiff := TauCeti.Real.isEquivalent_natCast_mul_exp_neg_sub hV h
  simp only [← hr] at hdiff
  have hmean := Real.tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hV h 1
  simp only [← hr] at hmean
  -- The first error is `O(log n / n)`, by the Poisson approximation with the mean of the count.
  have h₁ : (fun i ↦ G(V i, p i).real {G | ∀ v, ¬ G.IsIsolated v} - Real.exp (-r i)) =o[l]
      fun i ↦ Real.exp (-Real.exp (-c)) *
        (Real.exp (-c) * (Real.log (Fintype.card (V i)) ^ 2 / (2 * Fintype.card (V i)))) := by
    refine (IsBigO.of_bound' (.of_forall fun i ↦ ?_)).trans_isLittleO
      ((isBigO_tvDist_isolatedCount (.of_forall hr) hV h.isBoundedUnder_ge).trans_isLittleO ?_)
    · rw [Real.norm_of_nonneg tvDist_nonneg]
      exact (abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_le_tvDist (p i)
        (r i)).trans (half_le_self tvDist_nonneg)
    · exact (TauCeti.Real.isLittleO_log_div_log_sq_div.comp_tendsto hn).trans_isBigO
        (isBigO_log_sq_div _ c)
  -- The second error is `e^(-r) - exp(-n e^(-n p)) ~ exp(-e^(-c)) (n e^(-n p) - r)`.
  have h₂ := ((Real.hasStrictDerivAt_exp (-Real.exp (-c))).isEquivalent_sub
    (Real.exp_ne_zero _)).comp_tendsto
      (hmean.neg.prodMk_nhds (TauCeti.Real.tendsto_natCast_mul_exp_neg_nhds_exp_neg
        (hV.eventually_gt_atTop 0) h).neg)
  simp only [Function.comp_def, neg_sub_neg, smul_eq_mul] at h₂
  have h₃ := h₂.trans (hdiff.mul (IsEquivalent.refl (u := fun _ ↦ Real.exp (-Real.exp (-c)))))
  refine ((h₃.congr_right (.of_forall fun i ↦ mul_comm _ _)).add_isLittleO h₁).congr_left
    (.of_forall fun i ↦ ?_)
  simp only [Pi.add_apply]
  ring

/-- **The error of the limiting probability of no isolated vertex at the threshold for
connectivity.** If `n → ∞` and eventually `n p = log n + c`, then the probability that `G(V, p)` on
`n` vertices has no isolated vertex exceeds its limit `exp(-e^(-c))` by asymptotically
`exp(-e^(-c)) e^(-c) (log n)² / (2 n)`. -/
theorem isEquivalent_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_neg_exp_neg
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : ∀ᶠ i in l, (Fintype.card (V i) : ℝ) * p i = Real.log (Fintype.card (V i)) + c) :
    (fun i ↦ G(V i, p i).real {G | ∀ v, ¬ G.IsIsolated v} - Real.exp (-Real.exp (-c))) ~[l]
      fun i ↦ Real.exp (-Real.exp (-c)) *
        (Real.exp (-c) * (Real.log (Fintype.card (V i)) ^ 2 / (2 * Fintype.card (V i)))) := by
  refine (isEquivalent_binomialRandom_real_setOf_forall_not_isIsolated_sub (p := p) hV
    (tendsto_const_nhds.congr' (h.mono fun _ hi ↦ eq_sub_of_add_eq' hi.symm))).congr_left ?_
  filter_upwards [h, hV.eventually_gt_atTop 0] with i hi hn
  rw [hi, Real.exp_neg_log_add (Nat.cast_pos.2 hn), mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

/-- **The Poisson law with mean `n e^(-n p)` is at distance of exact order `(log n)² / n`.** If
`n → ∞` and `n p - log n` converges, then the total variation distance between the law of the number
of isolated vertices of `G(V, p)` on `n` vertices and the Poisson law with mean `n e^(-n p)` is of
exact order `(log n)² / n`. With the mean of the count itself it is `O(log n / n)`
(`isBigO_tvDist_isolatedCount`). -/
theorem isTheta_tvDist_isolatedCount {lam : ι → ℝ≥0}
    (hlam : ∀ᶠ i in l, (lam i : ℝ) =
      Fintype.card (V i) * Real.exp (-(Fintype.card (V i) * p i)))
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - Real.log (Fintype.card (V i))) l
      (𝓝 c)) :
    (fun i ↦ tvDist (G(V i, p i).map isolatedCount) (poissonMeasure (lam i))) =Θ[l]
      fun i ↦ Real.log (Fintype.card (V i)) ^ 2 / Fintype.card (V i) := by
  have hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hV
  constructor
  · -- Compare with the Poisson law of mean `r = n (1 - p)^(n - 1)`, the mean of the count.
    choose r hr using fun i ↦ exists_nnreal_eq_card_mul_one_sub_pow (V i) (p i)
    have hdiff := (TauCeti.Real.isEquivalent_natCast_mul_exp_neg_sub hV h).isBigO
    simp only [← hr] at hdiff
    have h₁ := (isBigO_tvDist_isolatedCount (.of_forall hr) hV h.isBoundedUnder_ge).trans
      (TauCeti.Real.isLittleO_log_div_log_sq_div.comp_tendsto hn).isBigO
    have h₂ : (fun i ↦ tvDist (poissonMeasure (r i)) (poissonMeasure (lam i))) =O[l]
        fun i ↦ Real.log (Fintype.card (V i)) ^ 2 / Fintype.card (V i) := by
      refine (IsBigO.of_bound 2 ?_).trans (hdiff.trans ?_)
      · filter_upwards [hlam] with i hi
        rw [Real.norm_of_nonneg tvDist_nonneg, ← hi, Real.norm_eq_abs, abs_sub_comm]
        linarith [tvDist_poissonMeasure_le (r i) (lam i),
          Real.one_sub_le_exp_neg |(r i : ℝ) - lam i|]
      · refine (isBigO_const_mul_self (Real.exp (-c) / 2) _ l).congr_left fun i ↦ ?_
        ring
    refine (IsBigO.of_bound' (.of_forall fun i ↦ ?_)).trans (h₁.add h₂)
    rw [Real.norm_of_nonneg tvDist_nonneg,
      Real.norm_of_nonneg (add_nonneg tvDist_nonneg tvDist_nonneg)]
    exact tvDist_triangle _ (poissonMeasure (r i)) _
  · -- The masses at `0` already differ by this much.
    refine (isBigO_log_sq_div _ c).trans <|
      (isEquivalent_binomialRandom_real_setOf_forall_not_isIsolated_sub hV h).isBigO_symm.trans
        (.of_bound' ?_)
    filter_upwards [hlam] with i hi
    rw [Real.norm_of_nonneg tvDist_nonneg, ← hi]
    exact (abs_binomialRandom_real_setOf_forall_not_isIsolated_sub_exp_le_tvDist (p i)
      (lam i)).trans (half_le_self tvDist_nonneg)

/-- **The rate of the Poisson limit at the threshold for connectivity.** If `n → ∞` and eventually
`n p = log n + c`, then the total variation distance between the law of the number of isolated
vertices of `G(V, p)` on `n` vertices and its limit, the Poisson law with mean `e^(-c)`, is of exact
order `(log n)² / n`. -/
theorem isTheta_tvDist_isolatedCount_of_eq_exp_neg {lam : ℝ≥0} (hlam : (lam : ℝ) = Real.exp (-c))
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : ∀ᶠ i in l, (Fintype.card (V i) : ℝ) * p i = Real.log (Fintype.card (V i)) + c) :
    (fun i ↦ tvDist (G(V i, p i).map isolatedCount) (poissonMeasure lam)) =Θ[l]
      fun i ↦ Real.log (Fintype.card (V i)) ^ 2 / Fintype.card (V i) := by
  refine isTheta_tvDist_isolatedCount ?_ hV
    (tendsto_const_nhds.congr' (h.mono fun _ hi ↦ eq_sub_of_add_eq' hi.symm))
  filter_upwards [h, hV.eventually_gt_atTop 0] with i hi hn
  rw [hi, Real.exp_neg_log_add (Nat.cast_pos.2 hn), mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'),
    hlam]

end Threshold

end TauCeti.Probability
