/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Poisson.MGF
public import TauCeti.Probability.PopulationSampling.Finite
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.PopulationSampling.ConvexOrder

/-!
# Poisson moment bounds for sample sums of finite populations

Let `x : κ → ℝ` be a finite population with values in `[0, 1]`, and draw a sample indexed by a
finite type `ι` from it, with or without replacement. This file proves that the sample sum
`∑ i, y i` has the upper and the lower Poisson moment bounds (`HasPoissonUpperMGF`,
`HasPoissonLowerMGF`) with parameter `m = |ι| (∑ k, x k) / |κ|`, the mean of the sample sum.
Every Chernoff tail bound derived from these predicates therefore applies to sample sums, for
instance to a hypergeometric count (a population of zeros and ones sampled without replacement).

With replacement, the sample is a family of `|ι|` independent draws from the empirical measure of
`x`, each with values in `[0, 1]` and mean `(∑ k, x k) / |κ|`, so the bound for independent
bounded sums applies. Without replacement, Hoeffding's comparison of the convex means of the two
sampling laws, applied to `y ↦ exp (t y)`, bounds the moment generating function by the one with
replacement. Both results hold without any condition on the sizes of `ι` and `κ`: when no
(injective) index map exists, the corresponding sampling law is the zero measure.

## Main statements

* `TauCeti.Probability.hasPoissonMGF_sum_sampleWithReplacement`: the bounds with replacement;
* `TauCeti.Probability.hasPoissonMGF_sum_sampleWithoutReplacement`: the bounds without
  replacement.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963), 13–30, Section 6.
* For populations of zeros and ones, the PaperLib library of google-deepmind/formal-papers
  (commit `91adefe`) bounds the moment generating function of the hypergeometric law by the
  binomial one (`PaperLib.Probability.Concentration.hypergeometricMGF_le_binomial`,
  `WithoutReplacement.lean`), and cslib-frontier (commit `25d6133`) proves the upper Chernoff tail
  without replacement as a count of subsets (`Cslib.Hypergeometric.without_replacement_chernoff`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset

namespace TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- **Poisson moment bounds with replacement.** For a population `x : κ → ℝ` with values in
`[0, 1]`, the sum of a sample drawn with replacement has the upper and the lower Poisson moment
bounds with parameter `|ι| (∑ k, x k) / |κ|`, its mean. -/
theorem hasPoissonMGF_sum_sampleWithReplacement {x : κ → ℝ} (hx : ∀ k, x k ∈ Set.Icc 0 1) :
    HasPoissonUpperMGF (fun y : ι → ℝ ↦ ∑ i, y i)
        (Fintype.card ι * (∑ k, x k) / Fintype.card κ)
        (sampleWithReplacement (ι := ι) (Measure.dirac x)) ∧
      HasPoissonLowerMGF (fun y : ι → ℝ ↦ ∑ i, y i)
        (Fintype.card ι * (∑ k, x k) / Fintype.card κ)
        (sampleWithReplacement (ι := ι) (Measure.dirac x)) := by
  set R := sampleWithReplacement (ι := ι) (Measure.dirac x) with hRdef
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rcases isEmpty_or_nonempty ι with hι | hι
    · -- Both index types are empty: the sample is the empty word and its sum is `0`.
      have : IsProbabilityMeasure R := isProbabilityMeasure_sampleWithReplacement _
      simp [hasPoissonUpperMGF_iff, hasPoissonLowerMGF_iff, mgf]
    · -- No index map exists, so sampling with replacement is the zero measure.
      simp [R, hasPoissonUpperMGF_iff, hasPoissonLowerMGF_iff, mgf_zero_measure]
  -- The sample is a family of independent draws from the empirical measure of `x`.
  have hR : R = Measure.pi fun _ : ι ↦ (empiricalMeasureOfFintype x : Measure ℝ) := by
    rw [hRdef, sampleWithReplacement_dirac, ← pi_empiricalMeasureOfFintype_eq_map_uniformOn,
      ProbabilityMeasure.toMeasure_pi]
  have hind : iIndepFun (fun i (y : ι → ℝ) ↦ y i) R := by
    rw [hR]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have h01 : ∀ i ∈ (univ : Finset ι), ∀ᵐ y ∂R, y i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i _
    rw [hRdef, sampleWithReplacement_dirac, ae_map_iff (measurable_readPopulation x).aemeasurable
      (measurableSet_Icc.preimage (measurable_pi_apply i))]
    exact .of_forall fun k ↦ hx (k i)
  have hmean : ∑ i, ∫ y, y i ∂R = Fintype.card ι * (∑ k, x k) / Fintype.card κ := by
    simp_rw [hR, integral_eval, integral_empiricalMeasureOfFintype_of_measurableSingletonClass]
    simp only [smul_eq_mul, sum_const, card_univ, nsmul_eq_mul]
    ring
  obtain ⟨-, hup, hlow⟩ :=
    hind.mgf_sum_le_prod_of_mem_Icc (fun i _ ↦ (measurable_pi_apply i).aemeasurable) h01
  exact ⟨hup _ hmean.le, hlow _ hmean.ge⟩

/-- **Poisson moment bounds without replacement.** For a population `x : κ → ℝ` with values in
`[0, 1]`, the sum of a sample drawn without replacement has the upper and the lower Poisson moment
bounds with parameter `|ι| (∑ k, x k) / |κ|`, its mean. When `|ι| > |κ|` the law is the zero
measure and the bounds hold trivially. -/
theorem hasPoissonMGF_sum_sampleWithoutReplacement {x : κ → ℝ} (hx : ∀ k, x k ∈ Set.Icc 0 1) :
    HasPoissonUpperMGF (fun y : ι → ℝ ↦ ∑ i, y i)
        (Fintype.card ι * (∑ k, x k) / Fintype.card κ)
        (sampleWithoutReplacement (ι := ι) (Measure.dirac x)) ∧
      HasPoissonLowerMGF (fun y : ι → ℝ ↦ ∑ i, y i)
        (Fintype.card ι * (∑ k, x k) / Fintype.card κ)
        (sampleWithoutReplacement (ι := ι) (Measure.dirac x)) := by
  obtain ⟨hup, hlow⟩ := hasPoissonMGF_sum_sampleWithReplacement (ι := ι) hx
  -- The law without replacement is a pushforward of a finite measure on a finite type, so every
  -- function of the sample is integrable.
  have hint (t : ℝ) : Integrable (fun y : ι → ℝ ↦ exp (t * ∑ i, y i))
      (sampleWithoutReplacement (ι := ι) (Measure.dirac x)) := by
    rw [sampleWithoutReplacement_dirac, integrable_map_measure (by fun_prop)
      (measurable_readPopulation x).aemeasurable]
    exact .of_finite
  -- Hoeffding's comparison bounds the moment generating function by the one with replacement.
  have hmgf (t : ℝ) : mgf (fun y : ι → ℝ ↦ ∑ i, y i)
      (sampleWithoutReplacement (ι := ι) (Measure.dirac x)) t ≤
        mgf (fun y : ι → ℝ ↦ ∑ i, y i) (sampleWithReplacement (ι := ι) (Measure.dirac x)) t := by
    rcases isEmpty_or_nonempty (ι ↪ κ) with hι | ⟨⟨e⟩⟩
    · simp [mgf_zero_measure, mgf_nonneg]
    · exact mgf_sum_sampleWithoutReplacement_le x e t
  exact ⟨hasPoissonUpperMGF_iff.2 fun t ht ↦ ⟨hint t, (hmgf t).trans (hup.mgf_le ht)⟩,
    hasPoissonLowerMGF_iff.2 fun t ht ↦ ⟨hint t, (hmgf t).trans (hlow.mgf_le ht)⟩⟩

end TauCeti.Probability
