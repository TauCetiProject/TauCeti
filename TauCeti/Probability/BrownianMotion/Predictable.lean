/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.BrownianMotion.Regularity

/-!
# Predictable versions of filtered Brownian motion

A Brownian motion adapted to a raw filtration need not itself be literally predictable:
its paths are only almost surely continuous. This file selects a predictable version agreeing
with the original process at every time outside one common null set. The version retains the
native Brownian law and increment independence from the past in the original filtration.
Neither completion nor right continuity of that filtration is needed. A filtered pre-Brownian
motion without any path regularity has a predictable Brownian modification on the same filtration.

The selection uses the lagged-step predictable approximation for adapted continuous processes.
It supplies a literally progressive process for stopped evaluations and stochastic integration;
it does not make all exceptional paths continuous or all null sets visible at time zero.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Chapters 1–2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- A filtered pre-Brownian motion with almost-surely continuous paths has a predictable
indistinguishable Brownian version on the same raw filtration. The selected version is still
adapted and has increments independent of the past, not merely the same marginal laws. -/
theorem exists_isStronglyPredictable_isBrownianReal_indist
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∃ W : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ W ∧ IsBrownianReal W P ∧
      IsFilteredPreBrownianReal ℱ W P ∧ W ≡ᵐ[P] B := by
  obtain ⟨W, hW, hcont, heq⟩ :=
    hB.adapted.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous hc
  have hFW := hB.congr hW.isStronglyProgressive.stronglyAdapted.adapted heq.symm.ae_eq_eval
  exact ⟨W, hW, ⟨hFW.toIsPreBrownianReal, hcont⟩, hFW, heq⟩

/-- Every filtered pre-Brownian motion, with no condition on its paths, has a predictable Brownian
modification on the same raw filtration, which is a pre-Brownian motion relative to it. -/
theorem exists_isStronglyPredictable_isBrownianReal_ae_eq (hB : IsFilteredPreBrownianReal ℱ B P) :
    ∃ W : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ W ∧ IsBrownianReal W P ∧
      IsFilteredPreBrownianReal ℱ W P ∧ ∀ t, W t =ᵐ[P] B t := by
  obtain ⟨Y, -, hYc, -, hYB⟩ := hB.toIsPreBrownianReal.exists_continuous_modification
  obtain ⟨W, hW, hWY⟩ :=
    hB.adapted.stronglyAdapted.exists_isStronglyPredictable_indist_of_forall_ae_eq_of_covBy
      (fun t ↦ (hYB t).symm) (.of_forall fun ω ↦ (hYc ω).isLeftContinuous)
      (.of_forall fun _ _ _ h ↦ (not_covBy_of_denselyOrdered h).elim)
  have hWB (t : ℝ≥0) : W t =ᵐ[P] B t := (hWY.ae_eq_eval t).trans (hYB t)
  have hFW := hB.congr hW.isStronglyProgressive.stronglyAdapted.adapted fun t ↦ (hWB t).symm
  refine ⟨W, hW, ⟨hFW.toIsPreBrownianReal, ?_⟩, hFW, hWB⟩
  filter_upwards [hWY] with ω hω using (hYc ω).congr fun t ↦ (hω t).symm

end TauCeti.Probability.IsFilteredPreBrownianReal
