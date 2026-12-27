/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.CountingPath
public import TauCeti.Probability.Process.Poisson.Regularization

/-!
# Counting measures of filtered Poisson processes

Almost sure right continuity gives almost sure monotonicity of the counting paths.
The independent Poisson increments then identify their counting measures as Poisson
random measures by `isPoissonRandomMeasure_countingPathMeasure_smul_nnvolume_iff`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability.IsFilteredPoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {α : ℝ≥0} {M : ℝ≥0 → Ω → ℕ} {P : Measure Ω}

/-- The random counting measure of an almost surely right-continuous filtered Poisson
process is a Poisson random measure with intensity `α` times Lebesgue measure, including
at rate zero. -/
theorem isPoissonRandomMeasure_countingPathMeasure
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) :
    IsPoissonRandomMeasure P (fun ω ↦ countingPathMeasure (M · ω)) ((α : ℝ≥0∞) • nnvolume) :=
  (isPoissonRandomMeasure_countingPathMeasure_smul_nnvolume_iff h.measurable_eval_nat
    (h.ae_monotone_of_isRightContinuous hrc) hrc).mpr
    ⟨h.eval_zero_ae_eq_zero.mono fun _ hω ↦ Nat.cast_eq_zero.mp hω,
      h.hasIndepIncrements_nat, fun s t _ ↦ h.hasLaw_sub_nat s t⟩

end TauCeti.Probability.IsFilteredPoissonProcess
