/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product masses of hypographs

For a measure `μ` and a real probability law `ν`, the real-valued product mass below a
profile `f` over a measurable domain `s` is the integral of `cdf ν ∘ f` over `s` against
`μ`. In particular this computes hypograph probabilities for independent coordinates. The
profile only needs to be a.e.-measurable on `s`; no continuity or boundedness assumption
is needed.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

/-- The real-valued product mass below a profile over a measurable domain is the integral of
the second law's cdf against the first measure. The profile only needs to be a.e.-measurable
on the domain. -/
theorem real_prod_hypograph {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} (hf : AEMeasurable f (μ.restrict s)) :
    (μ.prod ν).real {z : α × ℝ | z.1 ∈ s ∧ z.2 ≤ f z.1} =
      ∫ x in s, cdf ν (f x) ∂μ := by
  have hfg : ∀ᵐ x ∂μ, x ∈ s → f x = hf.mk f x := (ae_restrict_iff' hs).1 hf.ae_eq_mk
  have hA : MeasurableSet {z : α × ℝ | z.1 ∈ s ∧ z.2 ≤ hf.mk f z.1} :=
    (hs.preimage measurable_fst).inter
      (measurableSet_le measurable_snd (hf.measurable_mk.comp measurable_fst))
  have hset : {z : α × ℝ | z.1 ∈ s ∧ z.2 ≤ f z.1} =ᵐ[μ.prod ν]
      {z : α × ℝ | z.1 ∈ s ∧ z.2 ≤ hf.mk f z.1} := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [quasiMeasurePreserving_fst.ae hfg] with z hz
    exact and_congr_right fun h ↦ by rw [hz h]
  rw [measureReal_congr hset, measureReal_def, prod_apply hA,
    ← integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _), ← integral_indicator hs]
  refine integral_congr_ae (hfg.mono fun x hx ↦ ?_)
  by_cases hxs : x ∈ s
  · simpa [hxs, hx hxs, ← measureReal_def, Iic] using (cdf_eq_real ν (hf.mk f x)).symm
  · simp [hxs]

end MeasureTheory.Measure
