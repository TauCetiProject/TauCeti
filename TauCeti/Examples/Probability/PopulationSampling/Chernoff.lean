/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PopulationSampling.Finite
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Examples.Probability.Moments.Poisson.Coins
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.PopulationSampling.ConvexOrder
import TauCeti.Probability.PopulationSampling.PoissonMGF
import TauCeti.Probability.PopulationSampling.ProductMoments
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Chernoff bounds for two draws without replacement

Draw twice from four balls labelled `1, 1, 0, 0`. Both draws have mean `1/2`, but their
product has mean `1/6`. The Panconesi–Srinivasan condition holds for every subset of the
draws, strictly for the pair. At `t = log 2` this bounds the moment generating function
by `9/4`, the value for two independent fair coins. The chance of reaching twice the mean is
`1/6`, compared with the multiplicative Chernoff bound `e/4`.

For labels `1, 1, 0`, the mean square of the sum is `2` without replacement and `20/9`
with replacement. This gives a strict instance of Hoeffding's convex comparison. Negating
the square reverses the inequality. With only one ball, two draws without replacement are
impossible and even the comparison for the constant function `-1` fails.

The computations use `TauCeti.Probability.integral_prod_sampleWithoutReplacement` for the
joint moment, `Finset.map_sum_sampleWithoutReplacement_dirac_indicator` for the hypergeometric
law and `TauCeti.Examples.PoissonChernoff.exp_neg_klFun_two` for the upper bound.

## References

* R. Impagliazzo and V. Kabanets, *Constructive proofs of concentration bounds*, APPROX-RANDOM
  2010, Theorem 1.1.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
  Statist. Assoc. 58 (1963), Section 6.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open TauCeti.Probability

namespace TauCeti.Examples.PopulationSampling

/-! ### The cylinder condition and the upper tail -/

/-- Two marked and two unmarked balls. -/
abbrev fourBalls : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- The ordered labels of two balls drawn without replacement. -/
abbrev fourBallSample : Measure (Fin 2 → ℝ) :=
  sampleWithoutReplacement (Measure.dirac fourBalls)

private lemma fourBalls_eq_zero_or_one (i : Fin 4) : fourBalls i = 0 ∨ fourBalls i = 1 := by
  fin_cases i <;> simp [fourBalls]

private lemma fourBalls_mem_Icc (i : Fin 4) : fourBalls i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases fourBalls_eq_zero_or_one i with h | h <;> simp [h]

private lemma ae_fourBallSample_eq_zero_or_one (i : Fin 2) :
    ∀ᵐ y ∂fourBallSample, y i = 0 ∨ y i = 1 := by
  rw [fourBallSample, sampleWithoutReplacement_dirac]
  refine (ae_map_mem_range (Set.finite_range _).measurableSet
    (measurable_readPopulation fourBalls).aemeasurable).mono ?_
  rintro _ ⟨k, rfl⟩
  exact fourBalls_eq_zero_or_one (k i)

private lemma fourBalls_mean : (∑ k, fourBalls k) / Fintype.card (Fin 4) = 1 / 2 := by
  norm_num [fourBalls, Fin.sum_univ_four]

/-- Either draw is marked with probability `1/2`. -/
lemma integral_eval_fourBallSample (i : Fin 2) : ∫ y, y i ∂fourBallSample = 1 / 2 := by
  rw [fourBallSample, integral_eval_sampleWithoutReplacement fourBalls (Fin.castLEEmb (by decide)),
    smul_eq_mul, inv_mul_eq_div, fourBalls_mean]

/-- The product of the two draws has mean `1/6` because only one of the six unordered pairs
has both entries marked. -/
lemma integral_mul_fourBallSample : ∫ y, y 0 * y 1 ∂fourBallSample = 1 / 6 := by
  calc
    _ = normalizedEsymm 2 fourBalls := by
      simpa only [Fin.prod_univ_two, card_univ, Fintype.card_fin, fourBallSample] using
        integral_prod_sampleWithoutReplacement fourBalls
          (Fin.castLEEmb (by decide) : Fin 2 ↪ Fin 4) univ
    _ = _ := by
      rw [normalizedEsymm_def, esymm_fin_four.2.1]
      norm_num [fourBalls, Nat.choose]

-- The cylinder inequality is strict for the full pair, ruling out independence.
example : (∫ y, y 0 * y 1 ∂fourBallSample) <
    (∫ y, y 0 ∂fourBallSample) * ∫ y, y 1 ∂fourBallSample := by
  rw [integral_mul_fourBallSample, integral_eval_fourBallSample, integral_eval_fourBallSample]
  norm_num

/-- The Panconesi–Srinivasan condition with both parameters equal to `1/2`. -/
lemma integral_prod_fourBallSample_le (s : Finset (Fin 2)) :
    (∫ y, ∏ i ∈ s, y i ∂fourBallSample) ≤ ∏ _i ∈ s, (1 / 2 : ℝ) := by
  have h := integral_prod_sampleWithoutReplacement_le (fun k ↦ (fourBalls_mem_Icc k).1) s
  simpa only [fourBalls_mean, prod_const, fourBallSample] using h

-- At t = log 2 the bound for two fair coins is (3/2)².
example : mgf (fun y ↦ ∑ i, y i) fourBallSample (log 2) ≤ 9 / 4 := by
  have h01 (i : Fin 2) (_ : i ∈ univ) : ∀ᵐ y ∂fourBallSample, y i ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_fourBallSample_eq_zero_or_one i).mono fun y hy ↦ by
      rcases hy with h | h <;> simp [h]
  have h := mgf_sum_le_prod_of_cylinder (X := fun i (y : Fin 2 → ℝ) ↦ y i) (q := fun _ ↦ 1 / 2)
    (fun i _ ↦ (measurable_pi_apply i).aemeasurable) h01 fun s _ ↦ integral_prod_fourBallSample_le s
  refine (h.1 _ (log_nonneg one_le_two)).2.trans_eq ?_
  norm_num [prod_const, exp_log two_pos]

/-- The sum is two with probability `1/6`, since this happens precisely when both labels are one. -/
lemma fourBallSample_real_sum_eq_two :
    fourBallSample.real {y | ∑ i, y i = 2} = 1 / 6 := by
  rw [← integral_mul_fourBallSample,
    ← integral_indicator_one (measurableSet_eq_fun (by fun_prop) measurable_const)]
  refine integral_congr_ae ?_
  filter_upwards [ae_fourBallSample_eq_zero_or_one 0, ae_fourBallSample_eq_zero_or_one 1]
    with y h₀ h₁
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;>
    norm_num [Set.indicator_apply, Fin.sum_univ_two, h₀, h₁]

/-- The mean number of marked balls in a sample of two is one. -/
lemma integral_sum_fourBallSample : ∫ y, ∑ i, y i ∂fourBallSample = 1 := by
  rw [fourBallSample, integral_sum_sampleWithoutReplacement fourBalls (Fin.castLEEmb (by decide)),
    smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, fourBalls_mean]
  norm_num

-- Apply the without-replacement Poisson bound at twice the mean.
example : (1 : ℝ) / 6 ≤ exp 1 / 4 := by
  have h := (hasPoissonMGF_sum_sampleWithoutReplacement (ι := Fin 2) fourBalls_mem_Icc).1
  rw [← div_mul_eq_mul_div, ← smul_eq_mul,
    ← integral_sum_sampleWithoutReplacement fourBalls (Fin.castLEEmb (by decide)),
    integral_sum_fourBallSample] at h
  have htail := h.measureReal_ge_le_exp_neg_mul_klFun zero_le_one
  rw [PoissonChernoff.exp_neg_klFun_two, show ((1 : ℝ) + 1) * 1 = 2 by norm_num] at htail
  calc
    _ = fourBallSample.real {y | ∑ i, y i = 2} := fourBallSample_real_sum_eq_two.symm
    _ ≤ fourBallSample.real {y | 2 ≤ ∑ i, y i} := measureReal_mono fun _ hy ↦ ge_of_eq hy
    _ ≤ _ := htail

/-! ### Hoeffding's convex comparison -/

/-- Two marked balls and one unmarked ball. -/
abbrev threeBalls : Fin 3 → ℝ := ![1, 1, 0]

/-- Without replacement the two labels sum to one with probability `2/3` and to two
with probability `1/3`. -/
lemma integral_sum_sampleWithoutReplacement_threeBalls (f : ℝ → ℝ) :
    (∫ y, f (∑ i, y i) ∂sampleWithoutReplacement (ι := Fin 2) (Measure.dirac threeBalls)) =
      (2 * f 1 + f 2) / 3 := by
  have hlaw : HasLaw (fun y : Fin 2 → ℝ ↦ ∑ i, y i)
      ((hypergeometricMeasure 3 2 2).map (Nat.cast : ℕ → ℝ))
      (sampleWithoutReplacement (Measure.dirac threeBalls)) := by
    refine ⟨by fun_prop, ?_⟩
    let t : Finset (Fin 3) := {0, 1}
    have ht : threeBalls = (t : Set (Fin 3)).indicator 1 := by
      funext i
      fin_cases i <;> norm_num [threeBalls, t, Set.indicator_apply]
    rw [ht, t.map_sum_sampleWithoutReplacement_dirac_indicator]
    simp [t]
  refine (hlaw.integral_comp
    (integrable_map_cast_hypergeometricMeasure f 3 2 2).aestronglyMeasurable).trans ?_
  rw [integral_map_cast_hypergeometricMeasure f (by decide)]
  norm_num [sum_range_succ, ENNReal.toReal_div, Nat.choose]
  ring

/-- With replacement the nine ordered pairs give sums `0, 1, 2` with multiplicities `1, 4, 4`. -/
lemma integral_sum_sampleWithReplacement_threeBalls (f : ℝ → ℝ) :
    (∫ y, f (∑ i, y i) ∂sampleWithReplacement (ι := Fin 2) (Measure.dirac threeBalls)) =
      (f 0 + 4 * f 1 + 4 * f 2) / 9 := by
  rw [sampleWithReplacement_dirac, ← coe_univ, integral_map_uniformOn_finset,
    Fintype.sum_finTwoArrow]
  norm_num [Fintype.card_fun, Fin.sum_univ_three, Fin.sum_univ_two, threeBalls]
  ring

-- Hoeffding's comparison at the square gives 2 ≤ 20/9.
example : (2 : ℝ) ≤ 20 / 9 := by
  calc
    _ = ∫ y, (∑ i, y i) ^ 2 ∂sampleWithoutReplacement (ι := Fin 2)
        (Measure.dirac threeBalls) := by
      rw [integral_sum_sampleWithoutReplacement_threeBalls (· ^ 2)]
      norm_num
    _ ≤ ∫ y, (∑ i, y i) ^ 2 ∂sampleWithReplacement (ι := Fin 2)
        (Measure.dirac threeBalls) :=
      integral_sum_sampleWithoutReplacement_le threeBalls (Fin.castLEEmb (by decide))
        even_two.convexOn_pow
    _ = _ := by
      rw [integral_sum_sampleWithReplacement_threeBalls (· ^ 2)]
      norm_num

-- Without convexity the comparison can be reversed strictly.
example :
    (∫ y, -(∑ i, y i) ^ 2 ∂sampleWithReplacement (ι := Fin 2) (Measure.dirac threeBalls)) <
      ∫ y, -(∑ i, y i) ^ 2 ∂sampleWithoutReplacement (ι := Fin 2) (Measure.dirac threeBalls) := by
  rw [integral_neg, integral_neg, integral_sum_sampleWithReplacement_threeBalls (· ^ 2),
    integral_sum_sampleWithoutReplacement_threeBalls (· ^ 2)]
  norm_num

-- The constant convex function -1 detects the loss of mass for an infeasible sample.
example (x : Fin 1 → ℝ) :
    ¬ ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
      (∫ y, f (∑ i, y i) ∂sampleWithoutReplacement (ι := Fin 2) (Measure.dirac x)) ≤
        ∫ y, f (∑ i, y i) ∂sampleWithReplacement (ι := Fin 2) (Measure.dirac x) := by
  intro h
  have := isProbabilityMeasure_sampleWithReplacement (ι := Fin 2) (Measure.dirac x)
  have hle := h _ (convexOn_const (-1) convex_univ)
  rw [sampleWithoutReplacement_eq_zero_of_card_lt (by simp)] at hle
  norm_num [-sampleWithReplacement_dirac] at hle

end TauCeti.Examples.PopulationSampling
