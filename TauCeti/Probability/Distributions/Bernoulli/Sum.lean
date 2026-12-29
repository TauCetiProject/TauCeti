/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Support

/-!
# Finite sums of Bernoulli variables

Let `Bᵢ`, for `i` in a finite set `s`, be random variables with values `1` and `0` and success
probabilities `pᵢ`. No independence is assumed. The sum `∑_{i ∈ s} Bᵢ` counts the successes, so it
almost surely takes one of the values `0, …, |s|`. Hence every function of it is integrable, and its
mean is `∑_{i ∈ s} pᵢ`.

## Main results

* `TauCeti.Probability.ae_exists_sum_eq_natCast_of_hasLaw_bernoulliMeasure`: the sum is almost
  surely a natural number that is at most the number of variables.
* `TauCeti.Probability.integrable_comp_sum_of_hasLaw_bernoulliMeasure`: every function of the sum is
  integrable.
* `TauCeti.Probability.integral_sum_of_hasLaw_bernoulliMeasure`: the mean of the sum.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω ι R : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {p : ι → unitInterval}
  {s : Finset ι}

/-- A finite sum of Bernoulli variables almost surely takes one of the values `0, …, n`, where `n`
is the number of variables. The variables need not be independent. -/
theorem ae_exists_sum_eq_natCast_of_hasLaw_bernoulliMeasure [AddCommMonoidWithOne R]
    [MeasurableSpace R] [MeasurableSingletonClass R] {B : ι → Ω → R}
    (hB : ∀ i ∈ s, HasLaw (B i) Ber(1, 0, p i) P) :
    ∀ᵐ ω ∂P, ∃ k ≤ s.card, ∑ i ∈ s, B i ω = (k : R) := by
  classical
  filter_upwards [(Finset.eventually_all s).2 fun i hi =>
    (hB i hi).ae_eq_or_eq_of_bernoulliMeasure] with ω hω
  refine ⟨(s.filter fun i => B i ω = 1).card, Finset.card_filter_le _ _, ?_⟩
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases eq_or_ne (B i ω) 1 with h | h
  · simp [h]
  · simp [(hω i hi).resolve_left h]

/-- Every function of a finite sum of Bernoulli variables is integrable, since the sum takes
finitely many values. The variables need not be independent. -/
theorem integrable_comp_sum_of_hasLaw_bernoulliMeasure [AddCommMonoidWithOne R] [MeasurableSpace R]
    [MeasurableSingletonClass R] [MeasurableAdd₂ R] [IsFiniteMeasure P] {E : Type*}
    [NormedAddCommGroup E] {B : ι → Ω → R} (hB : ∀ i ∈ s, HasLaw (B i) Ber(1, 0, p i) P)
    (f : R → E) : Integrable (fun ω => f (∑ i ∈ s, B i ω)) P := by
  have hs : AEMeasurable (fun ω => ∑ i ∈ s, B i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i hi => (hB i hi).aemeasurable
  have hfin : ((fun k : ℕ => (k : R)) '' Set.Iic s.card).Finite := (Set.finite_Iic _).image _
  have hae : ∀ᵐ x ∂P.map fun ω => ∑ i ∈ s, B i ω, x ∈ (fun k : ℕ => (k : R)) '' Set.Iic s.card :=
    (ae_map_iff hs hfin.measurableSet).2 <|
      (ae_exists_sum_eq_natCast_of_hasLaw_bernoulliMeasure hB).mono
        fun ω ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩
  have hf : Integrable f (P.map fun ω => ∑ i ∈ s, B i ω) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact IntegrableOn.of_finite hfin
  exact hf.comp_aemeasurable hs

/-- The mean of a finite sum of Bernoulli variables is the sum of the success probabilities. The
variables need not be independent. -/
theorem integral_sum_of_hasLaw_bernoulliMeasure {B : ι → Ω → ℝ}
    (hB : ∀ i ∈ s, HasLaw (B i) Ber(1, 0, p i) P) :
    ∫ ω, ∑ i ∈ s, B i ω ∂P = ∑ i ∈ s, (p i : ℝ) := by
  have hint (i : ι) (hi : i ∈ s) : Integrable (B i) P :=
    memLp_one_iff_integrable.1 ((hB i hi).memLp_comp_bernoulliMeasure id 1)
  rw [integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun i hi => integral_of_hasLaw_bernoulliMeasure (hB i hi)

end TauCeti.Probability
