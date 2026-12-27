/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Binomial.Chernoff
public import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
public import TauCeti.Probability.Distributions.Poisson.ConvolutionPower
public import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Exponential tails of subcritical exploration walks

Let `x₀, x₁, …` be independent with a common law `ν` on `ℕ`. The exploration walk of a branching
process with offspring law `ν` is `1 + x₀ + ⋯ + x_{s-1} - s`; the process survives past time `t`
only if this walk stays positive up to time `t`, which forces `x₀ + ⋯ + x_{t-1} ≥ t`. For
`ν = Bin(n, p)` this walk also dominates the walk exploring a cluster of the random graph
`G(n, p)` one vertex at a time, whose steps count only the vertices not yet seen, so after that
comparison the bounds here control cluster sizes. This file bounds the probability of the event
`x₀ + ⋯ + x_{t-1} ≥ t` when `ν` is a binomial law `Bin(n, p)` with `n p ≤ l` or a Poisson law
`Po(r)` with `r ≤ l`, for some `l ≤ 1`: it is at most

  `e^(-t I_l)`, where `I_l = l - 1 - log l`

is the Cramér rate of the Poisson law of mean `l` at `1` (for `l = 0` the bound is the trivial
`e^t`, as `log 0 = 0`). The sum is `Bin(t n, p)`, respectively `Po(t r)`, and both satisfy the
Poisson-type Chernoff bound `(m / t)^t e^(t - m)` at mean `m = t l`
(`TauCeti.Probability.binomial_real_ge_le_rpow_mul_exp`,
`TauCeti.Probability.measureReal_ge_le_rpow_mul_exp_of_mgf_le`), which is at most `e^(-t I_l)`.

## Main results

* `MeasureTheory.Measure.infinitePi_forall_lt_one_add_sum_le_convolutionPower`: the walk stays
  positive up to time `t` with probability at most `ν^{*t}[t, ∞)`;
* `TauCeti.Probability.binomial_convolutionPower_real_Ici_le_exp_neg`,
  `TauCeti.Probability.poissonMeasure_convolutionPower_real_Ici_le_exp_neg`: the bound
  `ν^{*t}[t, ∞) ≤ e^(-t I_l)`;
* `TauCeti.Probability.infinitePi_binomial_real_forall_lt_one_add_sum_le_exp_neg`,
  `TauCeti.Probability.infinitePi_poissonMeasure_real_forall_lt_one_add_sum_le_exp_neg`: the
  bound `e^(-t I_l)` for the walk itself.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press,
  2017, (4.3.10)–(4.3.12).
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press, 2007, proof of Theorem 2.3.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset

namespace MeasureTheory.Measure

/-- Under an infinite product of copies of a probability measure `ν` on `ℕ`, the exploration walk
`1 + x₀ + ⋯ + x_{s-1} - s` stays positive up to time `t` with probability at most the mass
`ν^{*t}[t, ∞)` that `t` independent samples of `ν` add up to at least `t`. -/
theorem infinitePi_forall_lt_one_add_sum_le_convolutionPower (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (t : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∀ s < t + 1, s < 1 + ∑ i ∈ range s, x i} ≤
      ν.convolutionPower t (Set.Ici t) := by
  have h := ν.infinitePi_setOf_sum_mem (range t) (T := Set.Ici t)
    MeasurableSet.of_discrete.nullMeasurableSet
  rw [card_range] at h
  rw [← h]
  -- At time `s = t` the walk is positive exactly when the first `t` samples add up to `≥ t`.
  exact measure_mono fun x hx ↦ Nat.lt_add_one_iff.1 (by simpa [add_comm] using hx t t.lt_add_one)

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- The optimized Poisson-type Chernoff bound `(m / t)^t e^(t - m)` at mean `m = t l` and threshold
`t` is at most `e^(-t I_l)`, where `I_l = l - 1 - log l`; it is equal to it for `l > 0` or `t = 0`.
-/
private lemma rpow_mul_exp_le_exp_neg {l : ℝ} (hl : 0 ≤ l) (t : ℕ) :
    ((t * l) / t : ℝ) ^ (t : ℝ) * exp (t - t * l) ≤ exp (-(t * (l - 1 - log l))) := by
  rcases t.eq_zero_or_pos with rfl | ht
  · simp
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  rw [mul_div_cancel_left₀ _ ht'.ne']
  rcases hl.eq_or_lt with rfl | hl
  · rw [zero_rpow ht'.ne', zero_mul]
    exact (exp_pos _).le
  rw [rpow_def_of_pos hl, ← exp_add]
  exact le_of_eq (congrArg exp (by ring))

/-- **Exponential tail of a sum of binomial samples.** If `n p ≤ l ≤ 1`, then `t` independent
samples of `Bin(n, p)` add up to at least `t` with probability at most `e^(-t I_l)`, where
`I_l = l - 1 - log l`. -/
theorem binomial_convolutionPower_real_Ici_le_exp_neg {n : ℕ} {p : unitInterval} {l : ℝ}
    (hl1 : l ≤ 1) (hnp : n * (p : ℝ) ≤ l) (t : ℕ) :
    ((binomial n p).convolutionPower t).real (Set.Ici t) ≤ exp (-(t * (l - 1 - log l))) := by
  have hl := (mul_nonneg n.cast_nonneg p.property.1).trans hnp
  have hset : Set.Ici t = {j : ℕ | (t : ℝ) ≤ (j : ℝ)} := by ext; simp
  rw [binomial_convolutionPower, hset]
  refine (binomial_real_ge_le_rpow_mul_exp (m := t * l) ?_ ?_).trans (rpow_mul_exp_le_exp_neg hl t)
  · rw [Nat.cast_mul, mul_assoc]
    gcongr
  · simpa using mul_le_mul_of_nonneg_left hl1 t.cast_nonneg

/-- **Exponential tail of a sum of Poisson samples.** If `r ≤ l ≤ 1`, then `t` independent samples
of `Po(r)` add up to at least `t` with probability at most `e^(-t I_l)`, where
`I_l = l - 1 - log l`. -/
theorem poissonMeasure_convolutionPower_real_Ici_le_exp_neg {r : NNReal} {l : ℝ}
    (hl1 : l ≤ 1) (hr : (r : ℝ) ≤ l) (t : ℕ) :
    ((poissonMeasure r).convolutionPower t).real (Set.Ici t) ≤ exp (-(t * (l - 1 - log l))) := by
  have hl := r.coe_nonneg.trans hr
  have hset : Set.Ici t = (Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici (t : ℝ) := by ext; simp
  rw [poissonMeasure_convolutionPower, hset, ← map_measureReal_apply measurable_from_nat
    measurableSet_Ici]
  -- The general bound is stated for the random variable `id`, whose value at `x` is `x`.
  refine (measureReal_ge_le_rpow_mul_exp_of_mgf_le (X := id) (m := t * l)
    (mul_nonneg t.cast_nonneg hl) (by simpa using mul_le_mul_of_nonneg_left hl1 t.cast_nonneg)
    (fun s _ ↦ integrable_exp_mul_id_map_cast_poissonMeasure _ s) fun s hs ↦ ?_).trans
    (rpow_mul_exp_le_exp_neg hl t)
  rw [Function.id_def, mgf_id_map_cast_poissonMeasure, exp_le_exp, NNReal.coe_mul,
    NNReal.coe_natCast]
  gcongr
  linarith [one_le_exp hs]

/-- **Exponential tail of a subcritical binomial exploration walk.** If `n p ≤ l ≤ 1`, then under
independent samples `x₀, x₁, …` of `Bin(n, p)` the walk `1 + x₀ + ⋯ + x_{s-1} - s` stays positive
up to time `t` with probability at most `e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem infinitePi_binomial_real_forall_lt_one_add_sum_le_exp_neg {n : ℕ} {p : unitInterval}
    {l : ℝ} (hl1 : l ≤ 1) (hnp : n * (p : ℝ) ≤ l) (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ binomial n p).real
        {x | ∀ s < t + 1, s < 1 + ∑ i ∈ range s, x i} ≤
      exp (-(t * (l - 1 - log l))) :=
  (ENNReal.toReal_mono (measure_ne_top _ _)
    ((binomial n p).infinitePi_forall_lt_one_add_sum_le_convolutionPower t)).trans
    (binomial_convolutionPower_real_Ici_le_exp_neg hl1 hnp t)

/-- **Exponential tail of a subcritical Poisson exploration walk.** If `r ≤ l ≤ 1`, then under
independent samples `x₀, x₁, …` of `Po(r)` the walk `1 + x₀ + ⋯ + x_{s-1} - s` stays positive up
to time `t` with probability at most `e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem infinitePi_poissonMeasure_real_forall_lt_one_add_sum_le_exp_neg {r : NNReal} {l : ℝ}
    (hl1 : l ≤ 1) (hr : (r : ℝ) ≤ l) (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure r).real
        {x | ∀ s < t + 1, s < 1 + ∑ i ∈ range s, x i} ≤
      exp (-(t * (l - 1 - log l))) :=
  (ENNReal.toReal_mono (measure_ne_top _ _)
    ((poissonMeasure r).infinitePi_forall_lt_one_add_sum_le_convolutionPower t)).trans
    (poissonMeasure_convolutionPower_real_Ici_le_exp_neg hl1 hr t)

end TauCeti.Probability
