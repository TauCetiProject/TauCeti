/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
public import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import TauCeti.Probability.RandomSums.Norm.Semicontinuity

/-!
# Pointwise comparison of randomized sums

A comparison of real Rademacher norms at almost every point passes to the randomized
Lᵖ seminorms by exchanging the two integrations. Neither the index types nor the
spaces of the two families need agree.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti

/-- Integrate a pointwise Rademacher comparison with the same constant. This includes
the exponents zero and infinity, and does not require the base measure to be finite. -/
theorem rademacherELpNorm_le_mul_of_ae_lawNorm_le {ι κ Ω E Y : Type*}
    [Fintype ι] [Fintype κ] [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure Ω} {p K : ℝ≥0∞} {d : ι → Ω → E} {e : κ → Ω → Y}
    (hd : ∀ i, AEStronglyMeasurable (d i) μ) (he : ∀ i, AEStronglyMeasurable (e i) μ)
    (h : ∀ᵐ ω ∂μ, rademacherMeasure.lawNorm p (fun i ↦ e i ω) ≤
      K * rademacherMeasure.lawNorm p (fun i ↦ d i ω)) :
    rademacherELpNorm e p μ ≤ K * rademacherELpNorm d p μ := by
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ he,
    rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hd]
  simp_rw [eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p ?_ (by simpa only [eNorm_eq_self] using h)
  borelize (κ → Y)
  exact ((Measure.lowerSemicontinuous_lawNorm rademacherMeasure p).measurable.comp_aemeasurable
    (AEStronglyMeasurable.of_eval (f := fun ω i ↦ e i ω) he).aemeasurable).aestronglyMeasurable

end TauCeti
