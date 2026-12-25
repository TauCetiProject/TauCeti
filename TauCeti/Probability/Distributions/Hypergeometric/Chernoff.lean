/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Moments.Poisson.Tail
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.PopulationSampling.PoissonMGF

/-!
# Chernoff bounds for the hypergeometric law

A hypergeometric count `H`, the number of marked objects in a sample of size `n` drawn without
replacement from a population of size `N` with `K` marked objects, has mean `m = n K / N`. Its
moment generating function is at most `exp (m (e^s - 1))` for every real `s`, the one of the
Poisson law with the same mean: the count is the sample sum of a population of zeros and ones,
and Hoeffding's comparison of sampling without and with replacement bounds the moment generating
function of such sums. So `H` has the upper and the lower Poisson moment bounds with parameter
`m`, and every multiplicative Chernoff bound derived from these predicates applies to it. Two
standard consequences are recorded: for `0 ≤ δ ≤ 1`,
`P(H ≥ (1 + δ) m) ≤ exp (-δ² m / 3)`, and for every `δ ≥ 0`, `P(H ≤ (1 - δ) m) ≤ exp (-δ² m / 2)`.
They hold for all parameters: outside the classical range `K ≤ N`, `n ≤ N`, the totalized law is
the zero measure.

## Main results

* `TauCeti.Probability.hasPoissonMGF_id_map_cast_hypergeometricMeasure`: the Poisson moment
  bounds;
* `TauCeti.Probability.hypergeometricMeasure_real_ge_le_exp_neg_sq_mul_div_three`: the upper
  tail for `δ ≤ 1`;
* `TauCeti.Probability.hypergeometricMeasure_real_le_le_exp_neg_sq_mul_div_two`: the lower tail.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963), 13–30, Section 6.
* M. Mitzenmacher, E. Upfal, *Probability and Computing*, 2nd ed., Cambridge University Press,
  2017, Chapter 4.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset

namespace TauCeti.Probability

/-- **Poisson moment bounds for the hypergeometric law.** The real hypergeometric law with
population size `N`, `K` marked objects and sample size `n` has the upper and the lower Poisson
moment bounds with parameter `n K / N`. In the classical range `K ≤ N`, `n ≤ N` this parameter is
the mean of the law; otherwise the law is the zero measure. -/
theorem hasPoissonMGF_id_map_cast_hypergeometricMeasure (N K n : ℕ) :
    HasPoissonUpperMGF id (n * K / N) ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) ∧
      HasPoissonLowerMGF id (n * K / N)
        ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) := by
  by_cases hK : K ≤ N
  swap
  · simp [hypergeometricMeasure_eq_zero_of_invalid, hK]
  -- Realize the law as the sample sum of a population on `Fin N` with `K` ones.
  set t : Finset (Fin N) := {i : Fin N | (i : ℕ) < K} with ht
  have hcard : #t = K := by rw [ht, Fin.card_filter_val_lt, min_eq_right hK]
  have hx : ∀ k, ((t : Set (Fin N)).indicator 1 k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    by_cases hk : k ∈ t <;> simp [hk]
  have hsum : ∑ k, (t : Set (Fin N)).indicator (1 : Fin N → ℝ) k = K := by
    simp [Set.indicator_apply, hcard]
  have hlaw := t.map_sum_sampleWithoutReplacement_dirac_indicator (ι := Fin n)
  rw [Fintype.card_fin, Fintype.card_fin, hcard] at hlaw
  obtain ⟨hup, hlow⟩ := hasPoissonMGF_sum_sampleWithoutReplacement (ι := Fin n) hx
  rw [Fintype.card_fin, Fintype.card_fin, hsum] at hup hlow
  have hS : Measurable fun y : Fin n → ℝ ↦ ∑ i, y i := by fun_prop
  rw [← hlaw, hasPoissonUpperMGF_map hS.aemeasurable aemeasurable_id,
    hasPoissonLowerMGF_map hS.aemeasurable aemeasurable_id]
  exact ⟨hup, hlow⟩

/-- **Upper Chernoff bound for the hypergeometric law.** For `0 ≤ δ ≤ 1`, a hypergeometric count
`H` with mean `m = n K / N` satisfies `P(H ≥ (1 + δ) m) ≤ exp (-δ² m / 3)`. -/
theorem hypergeometricMeasure_real_ge_le_exp_neg_sq_mul_div_three {N K n : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    (hypergeometricMeasure N K n).real {k | (1 + δ) * (n * K / N) ≤ (k : ℝ)} ≤
      exp (-(δ ^ 2 * (n * K / N) / 3)) := by
  have h := (hasPoissonMGF_id_map_cast_hypergeometricMeasure N K n).1
    |>.measureReal_ge_le_exp_neg_sq_mul_div_three hδ hδ₁
  rw [map_measureReal_apply measurable_from_nat (measurableSet_le measurable_const measurable_id),
    Set.preimage_ofPred_eq] at h
  simpa only [id_eq] using h

/-- **Lower Chernoff bound for the hypergeometric law.** For every `δ ≥ 0`, a hypergeometric count
`H` with mean `m = n K / N` satisfies `P(H ≤ (1 - δ) m) ≤ exp (-δ² m / 2)`. -/
theorem hypergeometricMeasure_real_le_le_exp_neg_sq_mul_div_two {N K n : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (hypergeometricMeasure N K n).real {k | (k : ℝ) ≤ (1 - δ) * (n * K / N)} ≤
      exp (-(δ ^ 2 * (n * K / N) / 2)) := by
  have h := (hasPoissonMGF_id_map_cast_hypergeometricMeasure N K n).2
    |>.measureReal_le_le_exp_neg_sq_mul_div_two hδ
  rw [map_measureReal_apply measurable_from_nat (measurableSet_le measurable_id measurable_const),
    Set.preimage_ofPred_eq] at h
  simpa only [id_eq] using h

end TauCeti.Probability
