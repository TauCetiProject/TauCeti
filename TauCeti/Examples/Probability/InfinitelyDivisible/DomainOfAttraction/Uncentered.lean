/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Levy.Moments
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Levy
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Uncentered
import TauCeti.Probability.Moments.Tail.Basic

/-!
# Normalized sums without centering: examples

Let `S n` be the sum of the first `n` of the independent identically distributed variables
`X 0, X 1, …`.

* For standard Lévy variables `X i` and `n ≥ 1`, `S n / n ^ 2` is again a standard Lévy variable.
  The `X i` are nonnegative, so their left tail is negligible, but the limit has index `1 / 2`. So
  the integrability of the summands is needed in
  `ProbabilityTheory.iIndepFun.exists_cgf_eq_and_charFunDensity_eq_stableDensity_of_integrable`.
* The spectrally positive law `S₀(1, 1, 1, 0)` of index `1` is stable but not strictly stable, so it
  is not the limit of any `S n / a n` with `a n > 0`, without centering.
-/

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter
open scoped Topology

namespace TauCeti.Examples.DomainOfAttractionUncentered

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- For independent standard Lévy variables, which are nonnegative and not integrable, `S n / n ^ 2`
converges in distribution, without centering, to the standard Lévy law, of index `1 / 2`. -/
example (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (levyMeasure 0 1) P)
    [IsProbabilityMeasure (levyMeasure 0 1)] :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ^ 2) atTop id
        (fun _ ↦ P) (levyMeasure 0 1) ∧
      IsStableLawWithIndex 2⁻¹ (levyMeasure 0 1) ∧
      (fun x ↦ P.real {ω | X 0 ω < -x}) =o[atTop] (fun x ↦ P.real {ω | x < X 0 ω}) ∧
      ¬ Integrable (X 0) P := by
  have hX (i : ℕ) := (hlaw i).aemeasurable
  have hstable : stableMeasure 2⁻¹ 1 1 1 = levyMeasure 0 1 := by
    simp [stableMeasure_one_half_one]
  refine ⟨?_, ?_, ?_, fun h ↦ not_integrable_id_levyMeasure one_pos 0 ?_⟩
  · refine (tendstoInDistribution_const (l := atTop) (μ' := levyMeasure 0 1)
      aemeasurable_id).congr_map (fun n ↦ by fun_prop) aemeasurable_id ?_ rfl
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [← hstable] at hlaw ⊢
    simpa [stableCentering_one_half_one] using (hindep.hasLaw_finset_sum_sub_div_stableMeasure hlaw
      (t := Finset.range n) (Finset.nonempty_range_iff.2 hn.ne')).map_eq.symm
  · rw [← hstable]
    exact isStableLawWithIndex_stableMeasure (by norm_num) (by simp) one_pos 1
  · have hpos : ∀ᵐ x ∂levyMeasure 0 1, 0 ≤ x := (ae_lt_levyMeasure 0 1).mono fun _ hx ↦ hx.le
    exact (measureReal_lt_neg_eventuallyEq_zero ((hlaw 0).ae_iff (by fun_prop) |>.2
      hpos)).trans_isLittleO (Asymptotics.isLittleO_zero _ _)
  · rw [← (hlaw 0).map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hX 0)).2 h

/-- The law `S₀(1, 1, 1, 0)` is not the limit in distribution of `S n / a n`, for any independent
identically distributed `X i` and any `a n > 0`. -/
example (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) [IsProbabilityMeasure (stableMeasure 1 1 1 0)] :
    ¬ TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / a n) atTop id
      (fun _ ↦ P) (stableMeasure 1 1 1 0) := by
  intro h
  have hstrict := hindep.iidSumLaw_eq_map_of_tendstoInDistribution hident (.of_forall ha)
    (isStableLawWithIndex_stableMeasure (by simp) (by simp) one_pos 0) h 2
  rw [iidSumLaw_stableMeasure_eq_map_mul_iff (by simp) (by simp),
    stableCentering_one_eq_zero_iff one_ne_zero 0 one_lt_two] at hstrict
  exact one_ne_zero hstrict

end TauCeti.Examples.DomainOfAttractionUncentered
