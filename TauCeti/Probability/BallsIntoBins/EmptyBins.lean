/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The number of empty bins

Throw the balls of a finite type `α` independently and uniformly into the `n` bins of a finite type
`β`; an outcome is a map `ω : α → β`, under the uniform law on all maps. The bins of a set `s`
all stay empty with probability `(1 - #s / n) ^ N`, where `N` is the number of balls. Hence the
number `R` of empty bins has mean `n (1 - 1/n) ^ N`, and its variance is at most its mean: two bins
stay empty together with probability `(1 - 2/n) ^ N ≤ (1 - 1/n) ^ (2 N)`, so the indicators of
distinct bins are negatively correlated.

In the language of the coupon collector, `R` is the number of coupon types missed by `N` draws.
Together with Chebyshev's inequality, these two moments show that `R` is concentrated around its
mean, which is how the coupon collector gives lower bounds on mixing times.

## Main results

* `TauCeti.Probability.uniformOn_real_forall_notMem`: the bins of `s` all stay empty with
  probability `(1 - #s / n) ^ N`.
* `TauCeti.Probability.integral_card_emptyBins`: the mean number of empty bins is
  `n (1 - 1/n) ^ N`.
* `TauCeti.Probability.integral_card_emptyBins_sq`: the mean square of the number of empty bins is
  `n (1 - 1/n) ^ N + n (n - 1) (1 - 2/n) ^ N`.
* `TauCeti.Probability.variance_card_emptyBins_le`: the variance of the number of empty bins is at
  most `n (1 - 1/n) ^ N`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Lemma 7.13.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {α β : Type*} [Fintype α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- **The bins of a set all stay empty.** If the balls of `α` are thrown uniformly into the bins of
`β`, no ball lands in a set `s` of bins with probability `(1 - #s / n) ^ N`, where `n` is the number
of bins and `N` the number of balls. -/
theorem uniformOn_real_forall_notMem [Nonempty β] (s : Finset β) :
    (uniformOn (Set.univ : Set (α → β))).real {ω | ∀ i, ω i ∉ s} =
      (1 - #s / Fintype.card β : ℝ) ^ Fintype.card α := by
  classical
  have hset : {ω : α → β | ∀ i, ω i ∉ s} = Set.univ.pi fun _ ↦ ((sᶜ : Finset β) : Set β) := by
    ext ω
    simp
  have hn : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [uniformOn_univ_pi, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, Finset.uniformOn_univ_real_finset, card_compl, prod_const,
    card_univ]
  rw [Nat.cast_sub (card_le_univ s), sub_div, div_self hn]

variable [DecidableEq β]

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- The number of empty bins is the sum of the indicators of the bins. -/
private theorem card_empty_eq_sum (ω : α → β) :
    (#{b | ∀ i, ω i ≠ b} : ℝ) = ∑ b, {ω : α → β | ∀ i, ω i ∉ ({b} : Finset β)}.indicator 1 ω := by
  rw [natCast_card_filter]
  refine sum_congr rfl fun b _ ↦ ?_
  simp [Set.indicator_apply]

/-- **The mean number of empty bins.** If the balls of `α` are thrown uniformly into the `n` bins of
`β`, the mean number of empty bins is `n (1 - 1/n) ^ N`, where `N` is the number of balls. -/
theorem integral_card_emptyBins :
    ∫ ω, (#{b | ∀ i, ω i ≠ b} : ℝ) ∂uniformOn (Set.univ : Set (α → β)) =
      Fintype.card β * (1 - 1 / Fintype.card β : ℝ) ^ Fintype.card α := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp
  simp_rw [card_empty_eq_sum]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_indicator_one .of_discrete, uniformOn_real_forall_notMem, card_singleton,
    sum_const, card_univ, nsmul_eq_mul, Nat.cast_one]

/-- **The second moment of the number of empty bins.** If the balls of `α` are thrown uniformly
into the `n` bins of `β`, the mean square of the number of empty bins is
`n (1 - 1/n) ^ N + n (n - 1) (1 - 2/n) ^ N`, where `N` is the number of balls: two distinct bins
stay empty together with probability `(1 - 2/n) ^ N`. -/
theorem integral_card_emptyBins_sq :
    ∫ ω, (#{b | ∀ i, ω i ≠ b} : ℝ) ^ 2 ∂uniformOn (Set.univ : Set (α → β)) =
      Fintype.card β * (1 - 1 / Fintype.card β : ℝ) ^ Fintype.card α +
        Fintype.card β * (Fintype.card β - 1) * (1 - 2 / Fintype.card β : ℝ) ^ Fintype.card α := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp
  set n : ℝ := (Fintype.card β : ℝ)
  set q₁ : ℝ := (1 - 1 / n) ^ Fintype.card α
  set q₂ : ℝ := (1 - 2 / n) ^ Fintype.card α
  -- The square is the sum of the indicators that two bins `a` and `b` both stay empty, which
  -- happens with probability `q₁` if `a = b` and `q₂` otherwise.
  have hsq (ω : α → β) : (#{b | ∀ i, ω i ≠ b} : ℝ) ^ 2 =
      ∑ a, ∑ b, {ω : α → β | ∀ i, ω i ∉ ({a, b} : Finset β)}.indicator 1 ω := by
    rw [card_empty_eq_sum, sq, sum_mul_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, mem_singleton, mem_insert, not_or,
      forall_and, Pi.one_apply, mul_ite, mul_one, mul_zero]
    by_cases ha : ∀ i, ¬ω i = a <;> by_cases hb : ∀ i, ¬ω i = b <;> simp [ha, hb]
  have hpair (a b : β) : (uniformOn (Set.univ : Set (α → β))).real
      {ω | ∀ i, ω i ∉ ({a, b} : Finset β)} = if a = b then q₁ else q₂ := by
    rw [uniformOn_real_forall_notMem]
    split_ifs with hab
    · simp [hab, q₁, n]
    · rw [card_pair hab]
      norm_num [q₂, n]
  have hsum (a : β) : ∑ b, (if a = b then q₁ else q₂) = q₁ + (n - 1) * q₂ := by
    have h (b : β) : (if a = b then q₁ else q₂) = q₂ + if a = b then q₁ - q₂ else 0 := by
      split_ifs <;> ring
    simp_rw [h, sum_add_distrib, sum_ite_eq, sum_const, card_univ, nsmul_eq_mul]
    simp only [mem_univ, ite_true, n]
    ring
  simp_rw [hsq]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    integral_indicator_one .of_discrete, hpair, hsum, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The variance of the number of empty bins.** If the balls of `α` are thrown uniformly into the
`n` bins of `β`, the variance of the number of empty bins is at most its mean `n (1 - 1/n) ^ N`,
where `N` is the number of balls. -/
theorem variance_card_emptyBins_le :
    Var[fun ω : α → β ↦ (#{b | ∀ i, ω i ≠ b} : ℝ); uniformOn Set.univ] ≤
      Fintype.card β * (1 - 1 / Fintype.card β : ℝ) ^ Fintype.card α := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have h0 : (fun ω : α → β ↦ (#{b | ∀ i, ω i ≠ b} : ℝ)) = 0 := by
      ext ω
      simp
    rw [h0, variance_zero]
    simp
  rw [variance_eq_sub .of_discrete]
  simp only [Pi.pow_apply]
  rw [integral_card_emptyBins_sq, integral_card_emptyBins]
  set n : ℝ := (Fintype.card β : ℝ)
  -- It remains to see that `n (n - 1) (1 - 2/n) ^ N ≤ n ^ 2 (1 - 1/n) ^ (2 N)`.
  rcases le_or_gt n 1 with hn | hn
  · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 Fintype.card_pos
    rw [show n = 1 by linarith]
    nlinarith [sq_nonneg ((1 - 1 / (1 : ℝ)) ^ Fintype.card α)]
  have hn2 : (2 : ℝ) ≤ n := by
    have h : 2 ≤ Fintype.card β := Nat.one_lt_cast.1 hn
    have h' : (2 : ℝ) ≤ (Fintype.card β : ℝ) := by exact_mod_cast h
    exact h'
  have h0 : 0 ≤ 1 - 2 / n := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hn2
  have hq₂ : (1 - 2 / n) ^ Fintype.card α ≤ ((1 - 1 / n) ^ Fintype.card α) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    gcongr
    have : (1 - 1 / n) ^ 2 = 1 - 2 / n + (1 / n) ^ 2 := by ring
    linarith [sq_nonneg (1 / n)]
  have : 0 ≤ (1 - 2 / n) ^ Fintype.card α := pow_nonneg h0 _
  have key : n * (n - 1) * (1 - 2 / n) ^ Fintype.card α ≤
      (n * (1 - 1 / n) ^ Fintype.card α) ^ 2 := by
    calc n * (n - 1) * (1 - 2 / n) ^ Fintype.card α
        ≤ n * n * (1 - 2 / n) ^ Fintype.card α := by gcongr; linarith
      _ ≤ n * n * ((1 - 1 / n) ^ Fintype.card α) ^ 2 := by gcongr
      _ = (n * (1 - 1 / n) ^ Fintype.card α) ^ 2 := by ring
  linarith

end TauCeti.Probability
