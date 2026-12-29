/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf

/-!
# Product masses of hypographs

For a measure `μ` and a real probability law `ν`, the real-valued product mass below a
profile `f` over a measurable domain `s` is the integral of `cdf ν ∘ f` over `s` against
`μ`. In particular this computes hypograph probabilities for independent coordinates. Only
the composite `cdf ν ∘ f` needs to be a.e.-measurable on `s`, so the profile can vary
arbitrarily within a plateau of the cdf.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

/-- The real-valued product mass below a profile over a measurable domain is the integral of
the second law's cdf against the first measure. Only the cdf of the profile needs to be
a.e.-measurable on the domain. -/
theorem real_prod_hypograph {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) {f : α → ℝ}
    (hf : AEMeasurable (fun x ↦ cdf ν (f x)) (μ.restrict s)) :
    (μ.prod ν).real {z : α × ℝ | z.1 ∈ s ∧ z.2 ≤ f z.1} =
      ∫ x in s, cdf ν (f x) ∂μ := by
  let g := hf.mk (fun x ↦ cdf ν (f x))
  have hfg : ∀ᵐ x ∂μ, x ∈ s → cdf ν (f x) = g x := (ae_restrict_iff' hs).1 hf.ae_eq_mk
  have hA : NullMeasurableSet {z : α × ℝ | z.1 ∈ s ∧ z.2 ≤ f z.1} (μ.prod ν) := by
    refine ⟨{z | z.1 ∈ s ∧ cdf ν z.2 ≤ g z.1}, (hs.preimage measurable_fst).inter
      (measurableSet_le ((monotone_cdf ν).measurable.comp measurable_snd)
        (hf.measurable_mk.comp measurable_fst)), Filter.eventuallyEqSet_iff.2 ?_⟩
    filter_upwards [quasiMeasurePreserving_fst.ae hfg,
      quasiMeasurePreserving_snd.ae ν.ae_cdf_le_cdf_iff] with z hz hy
    exact and_congr_right fun h ↦ by rw [← hz h, hy]
  rw [measureReal_def, prod_apply₀ hA, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ cdf_nonneg ν _) hf.aestronglyMeasurable, ← lintegral_indicator hs]
  congr 1
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;> simp [hx, ofReal_cdf, Iic]

end MeasureTheory.Measure
