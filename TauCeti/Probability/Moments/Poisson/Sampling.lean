/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Poisson.MGF
public import TauCeti.Probability.PopulationSampling.ConvexOrder
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Poisson moment bounds for sample sums of a population in `[0, 1]`

Let `x : κ → ℝ` be a finite population with values in `[0, 1]` and draw a sample indexed by a
finite type `ι`. Whether the sample is drawn with or without replacement, its sample sum has the
upper and the lower Poisson moment bounds (`HasPoissonUpperMGF`, `HasPoissonLowerMGF`) with
parameter `|ι| (∑ₖ xₖ) / |κ|`, which is the mean of the sample sum whenever a sample can be drawn.
Every Chernoff tail bound stated for these predicates therefore applies to sample sums, for
instance to a hypergeometric count.

With replacement, the draws are independent and each has mean `(∑ₖ xₖ) / |κ|`, so this is the
bound for independent `[0, 1]`-valued sums, `iIndepFun.mgf_sum_le_prod_of_mem_Icc`. Without
replacement, Hoeffding's comparison `mgf_sum_sampleWithoutReplacement_le` bounds the moment
generating function by the one with replacement.

When no sample can be drawn (no index map `ι → κ` with replacement, no embedding `ι ↪ κ` without
replacement), the sampling law is the zero measure and both bounds hold trivially.

## Main statements

* `TauCeti.Probability.hasPoissonMGF_sum_sampleWithReplacement`: the bounds with replacement.
* `TauCeti.Probability.hasPoissonMGF_sum_sampleWithoutReplacement`: the bounds without
  replacement.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963), 13–30, Section 6.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {x : κ → ℝ}

/-- **Poisson moment bounds with replacement.** For a population `x : κ → ℝ` with values in
`[0, 1]`, the sum of a sample indexed by `ι` drawn with replacement has the upper and the lower
Poisson moment bounds with parameter `|ι| (∑ₖ xₖ) / |κ|`. -/
theorem hasPoissonMGF_sum_sampleWithReplacement (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    HasPoissonUpperMGF (fun y : ι → ℝ ↦ ∑ i, y i)
        (Fintype.card ι * (∑ k, x k) / Fintype.card κ)
        (sampleWithReplacement (ι := ι) (Measure.dirac x)) ∧
      HasPoissonLowerMGF (fun y : ι → ℝ ↦ ∑ i, y i)
        (Fintype.card ι * (∑ k, x k) / Fintype.card κ)
        (sampleWithReplacement (ι := ι) (Measure.dirac x)) := by
  rcases isEmpty_or_nonempty (ι → κ) with h | h
  · simp
  obtain ⟨k₀⟩ := h
  -- Each uniform draw is a probability measure, since `κ` is nonempty as soon as `ι` is. The
  -- instance is passed by hand: the index `i` does not occur in its conclusion.
  have hprob (i : ι) : IsProbabilityMeasure (uniformOn (Set.univ : Set κ)) :=
    have : Nonempty κ := ⟨k₀ i⟩
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set ν := Measure.pi fun _ : ι ↦ uniformOn (Set.univ : Set κ)
  -- The draws `k ↦ x (k i)` are independent under `ν`, each with mean `(∑ₖ xₖ) / |κ|`.
  have hind : iIndepFun (fun i (k : ι → κ) ↦ x (k i)) ν :=
    @iIndepFun_pi _ _ _ _ _ hprob _ _ (fun _ ↦ x) fun _ ↦ (measurable_of_finite x).aemeasurable
  have hmean : ∑ i ∈ Finset.univ, ∫ k, x (k i) ∂ν =
      Fintype.card ι * (∑ k, x k) / Fintype.card κ := by
    have h (i : ι) : ∫ k, x (k i) ∂ν = (Fintype.card κ : ℝ)⁻¹ * ∑ k, x k := by
      have := hprob i
      rw [integral_comp_eval (measurable_of_finite x).aestronglyMeasurable,
        integral_uniformOn_univ, smul_eq_mul]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  obtain ⟨-, hup, hlow⟩ := hind.mgf_sum_le_prod_of_mem_Icc (s := Finset.univ)
    (fun _ _ ↦ (measurable_of_finite x).comp (measurable_pi_apply _) |>.aemeasurable)
    fun i _ ↦ ae_of_all _ fun k ↦ hx (k i)
  have hmap : sampleWithReplacement (ι := ι) (Measure.dirac x) = ν.map fun k i ↦ x (k i) := by
    rw [sampleWithReplacement_def, samplePopulation_dirac]
  have hY : AEMeasurable (fun (k : ι → κ) i ↦ x (k i)) ν :=
    (measurable_readPopulation x).aemeasurable
  have hS : AEMeasurable (fun y : ι → ℝ ↦ ∑ i, y i) (ν.map fun k i ↦ x (k i)) := by
    fun_prop
  rw [hmap, hasPoissonUpperMGF_map hY hS, hasPoissonLowerMGF_map hY hS]
  exact ⟨hup _ hmean.le, hlow _ hmean.ge⟩

/-- **Poisson moment bounds without replacement.** For a population `x : κ → ℝ` with values in
`[0, 1]`, the sum of a sample indexed by `ι` drawn without replacement has the upper and the lower
Poisson moment bounds with parameter `|ι| (∑ₖ xₖ) / |κ|`. -/
theorem hasPoissonMGF_sum_sampleWithoutReplacement (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    HasPoissonUpperMGF (fun y : ι → ℝ ↦ ∑ i, y i)
        (Fintype.card ι * (∑ k, x k) / Fintype.card κ)
        (sampleWithoutReplacement (ι := ι) (Measure.dirac x)) ∧
      HasPoissonLowerMGF (fun y : ι → ℝ ↦ ∑ i, y i)
        (Fintype.card ι * (∑ k, x k) / Fintype.card κ)
        (sampleWithoutReplacement (ι := ι) (Measure.dirac x)) := by
  rcases isEmpty_or_nonempty (ι ↪ κ) with h | h
  · simp
  obtain ⟨e⟩ := h
  obtain ⟨hup, hlow⟩ := hasPoissonMGF_sum_sampleWithReplacement (ι := ι) hx
  -- The law without replacement is the image of a finite measure on the finite type `ι → κ`.
  have hint (t : ℝ) : Integrable (fun y : ι → ℝ ↦ exp (t * ∑ i, y i))
      (sampleWithoutReplacement (ι := ι) (Measure.dirac x)) := by
    rw [sampleWithoutReplacement_dirac]
    exact (integrable_map_measure (by fun_prop) (measurable_readPopulation x).aemeasurable).2
      .of_finite
  exact ⟨hasPoissonUpperMGF_iff.2 fun t ht ↦
      ⟨hint t, (mgf_sum_sampleWithoutReplacement_le x e t).trans (hup.mgf_le ht)⟩,
    hasPoissonLowerMGF_iff.2 fun t ht ↦
      ⟨hint t, (mgf_sum_sampleWithoutReplacement_le x e t).trans (hlow.mgf_le ht)⟩⟩

end TauCeti.Probability
