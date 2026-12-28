/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Approximation.Poisson.ChenStein
public import TauCeti.Probability.RestrictedBoltzmannMachine.Examples
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.Probability.Approximation.Poisson.IncreasingCoupling
import TauCeti.Probability.Approximation.Poisson.MonotoneCoupling
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Families with and without increasing or decreasing couplings

`TauCeti.Probability.tvDist_le_of_increasingCoupling` and
`TauCeti.Probability.tvDist_le_of_monotoneCoupling` bound the distance between the law of a number
of indicators and the Poisson law with the same mean. They assume a coupling of the joint law `ξ` of
the indicators with its conditioned law given `xᵢ = true`, under which the other indicators do not
decrease, respectively do not increase. This file checks the two hypotheses on two families.

* For independent indicators, setting the `i`-th indicator to `true` and keeping the others is such
  a coupling, both increasing and decreasing. The error `Var W - λ + 2 ∑ pᵢ²` of the bound for
  increasing couplings is `∑ pᵢ²`, so that bound contains the bound of Barbour and Hall.
* Two equal indicators with probability `1/2` have no decreasing coupling. A decreasing coupling
  makes `xᵢ` and `xⱼ` negatively correlated for every `j ≠ i`
  (`TauCeti.Probability.measureReal_and_le_mul_of_monotoneCoupling`), but two equal indicators are
  positively correlated.

## Main statements

* `TauCeti.Examples.IncreasingCoupling.isCoupling_map_update_pi_bernoulliMeasure`: the coupling for
  independent indicators.
* `TauCeti.Examples.IncreasingCoupling.variance_sub_intensity_add_pi_bernoulliMeasure`: the error of
  the bound for independent indicators.
* `TauCeti.Examples.IncreasingCoupling.not_exists_decreasing_parityLaw`: two equal indicators have
  no decreasing coupling.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Theorems 4.14 and 4.19.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open TauCeti.RestrictedBoltzmannMachine (parityLaw)

namespace TauCeti.Examples.IncreasingCoupling

variable {ι : Type*} [Fintype ι]

/-! ### Independent indicators -/

section Independent

variable (p : ι → unitInterval)

/-- **The coupling of independent indicators.** If `x` has the law of independent indicators and the
`i`-th has positive probability, then setting `xᵢ` to `true` and keeping the others gives the law
conditioned on `xᵢ = true`. -/
theorem isCoupling_map_update_pi_bernoulliMeasure [DecidableEq ι] {i : ι} (hi : p i ≠ 0) :
    IsCoupling ((Measure.pi fun i ↦ bernoulliMeasure true false (p i)).map
        fun x ↦ (x, Function.update x i true))
      (Measure.pi fun i ↦ bernoulliMeasure true false (p i))
      ((Measure.pi fun i ↦ bernoulliMeasure true false (p i))[|{x | x i = true}]) := by
  refine isCoupling_map_prodMk_of_aemeasurable aemeasurable_id .of_discrete Measure.map_id ?_
  refine (cond_pi_preimage_eval_singleton (fun i ↦ bernoulliMeasure true false (p i))
    (measurableSet_singleton true) ?_).symm
  exact bernoulliMeasure_singleton_left_ne_zero (unitInterval.pos_iff_ne_zero.2 hi)

/-- For independent indicators with probabilities `pᵢ`, the error `Var W - λ + 2 ∑ pᵢ²` of the
bound for increasing couplings is `∑ pᵢ²`. -/
theorem variance_sub_intensity_add_pi_bernoulliMeasure :
    variance (fun x ↦ (occurrences x : ℝ)) (Measure.pi fun i ↦ bernoulliMeasure true false (p i)) -
        intensity (Measure.pi fun i ↦ bernoulliMeasure true false (p i)) +
      2 * ∑ i, (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real {x | x i = true} ^ 2 =
        ∑ i, (p i : ℝ) ^ 2 := by
  have hvar : variance (fun x ↦ (occurrences x : ℝ))
      (Measure.pi fun i ↦ bernoulliMeasure true false (p i)) = ∑ i, (p i : ℝ) * (1 - p i) := by
    have hocc : (fun x : ι → Bool ↦ (occurrences x : ℝ)) = ∑ i, fun x ↦ ((x i).toNat : ℝ) := by
      funext x
      simp [occurrences_eq_sum_toNat]
    rw [hocc, variance_sum_pi (X := fun _ (b : Bool) ↦ (b.toNat : ℝ)) fun _ ↦ .of_discrete]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.Probability.variance_bernoulliMeasure]
    simp
  simp only [hvar, coe_intensity, measureReal_pi_bernoulliMeasure_eval_eq_true, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The bound for increasing couplings, applied to independent indicators, is the bound of Barbour
and Hall: the number of successes is within `2 (1 - e^(-λ)) / λ · ∑ pᵢ²` of `Po(λ)`. -/
example :
    tvDist ((Measure.pi fun i ↦ bernoulliMeasure true false (p i)).map occurrences)
        (poissonMeasure (intensity (Measure.pi fun i ↦ bernoulliMeasure true false (p i)))) ≤
      2 * ((1 - Real.exp (-(∑ i, (p i : ℝ)))) / ∑ i, (p i : ℝ)) * ∑ i, (p i : ℝ) ^ 2 := by
  classical
  have h := tvDist_le_of_increasingCoupling (Measure.pi fun i ↦ bernoulliMeasure true false (p i))
    fun i hi ↦ ⟨_, isCoupling_map_update_pi_bernoulliMeasure p (i := i) ?_, ?_⟩
  · rw [variance_sub_intensity_add_pi_bernoulliMeasure, coe_intensity] at h
    simpa only [measureReal_pi_bernoulliMeasure_eval_eq_true] using h
  · rintro h0
    refine hi ((measureReal_eq_zero_iff).1 ?_)
    simp [h0]
  · rw [ae_map_iff .of_discrete .of_discrete]
    exact .of_forall fun x j hj ↦ (Function.update_of_ne hj _ _).ge

end Independent

/-! ### Two equal indicators -/

/-- The probability of an event under the law of two equal indicators. -/
private theorem measureReal_parityLaw (S : Set (Fin 2 → Bool)) [DecidablePred (· ∈ S)] :
    parityLaw.real S = (if (fun _ ↦ true) ∈ S then 1 / 2 else 0) +
      if (fun _ ↦ false) ∈ S then 1 / 2 else 0 := by
  have hS : S = (({x | x ∈ S} : Finset (Fin 2 → Bool)) : Set (Fin 2 → Bool)) := by simp
  conv_lhs => rw [hS, ← sum_measureReal_singleton, Finset.sum_filter,
    ← (finTwoArrowEquiv Bool).symm.sum_comp]
  simp [Fintype.sum_prod_type, Matrix.vecCons_const, Matrix.cons_fin_one]

/-- **Two equal indicators have no decreasing coupling.** The law of two equal indicators with
probability `1/2` does not satisfy the hypothesis of
`TauCeti.Probability.tvDist_le_of_monotoneCoupling`, at either index. -/
theorem not_exists_decreasing_parityLaw (i : Fin 2) :
    ¬ ∃ γ : Measure ((Fin 2 → Bool) × (Fin 2 → Bool)),
      IsCoupling γ parityLaw (parityLaw[|{x | x i = true}]) ∧
        ∀ᵐ z ∂γ, ∀ j, j ≠ i → z.2 j ≤ z.1 j := by
  rintro ⟨γ, hγ, hle⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have h := measureReal_and_le_mul_of_monotoneCoupling hγ (hle.mono fun z hz ↦ hz j hj)
  have hone (k : Fin 2) : parityLaw.real {x | x k = true} = 1 / 2 := by
    rw [measureReal_parityLaw]
    simp
  have hboth : parityLaw.real {x | x i = true ∧ x j = true} = 1 / 2 := by
    rw [measureReal_parityLaw]
    simp
  rw [hone, hone, hboth] at h
  norm_num at h

end TauCeti.Examples.IncreasingCoupling
