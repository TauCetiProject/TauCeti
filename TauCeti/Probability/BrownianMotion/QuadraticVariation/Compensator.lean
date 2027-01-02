/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Martingale.Local.QuadraticVariation
import TauCeti.Probability.BrownianMotion.LevyCharacterization
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# The quadratic variation of Brownian motion as a compensator

For a real pre-Brownian motion `B` relative to a filtration, the process `A t = t` is a quadratic
variation of `B` in the sense of `TauCeti.IsQuadraticVariation`: `B² - B 0² - t` is a martingale.
If the paths of `B` are almost surely continuous, every quadratic variation of `B` is therefore
indistinguishable from `t`, by `TauCeti.IsQuadraticVariation.indist`.

Conversely, by Lévy's characterization, an adapted real local martingale with almost surely
continuous paths which starts at zero and has quadratic variation `t` is a Brownian motion relative
to the filtration.

## Main statements

* `TauCeti.Probability.IsFilteredPreBrownianReal.isQuadraticVariation`: the quadratic variation of
  Brownian motion is `t`.
* `MeasureTheory.StronglyAdapted.isFilteredPreBrownianReal_of_isQuadraticVariation`: Lévy's
  characterization in terms of the quadratic variation.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, §§1 and 3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **The quadratic variation of Brownian motion is `t`.** The paths need not be continuous. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.isQuadraticVariation {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) : IsQuadraticVariation ℱ P B fun t _ ↦ (t : ℝ) where
  isStronglyProgressive _ :=
    (NNReal.continuous_coe.comp continuous_subtypeVal).measurable.stronglyMeasurable.comp_measurable
      measurable_fst
  ae_continuous := ae_of_all _ fun _ ↦ NNReal.continuous_coe
  ae_monotone := ae_of_all _ fun _ ↦ NNReal.coe_mono
  ae_apply_zero := ae_of_all _ fun _ ↦ NNReal.coe_zero
  locally_martingale := by
    refine .of_prop (hB.martingale_sq_sub.congr (fun t ↦ ?_) fun t ↦ ?_)
    · have h (s : ℝ≥0) (hs : s ≤ t) : StronglyMeasurable[ℱ t] fun ω ↦ ‖B s ω‖ ^ 2 :=
        ((hB.adapted.stronglyAdapted s).mono (ℱ.mono hs)).norm.pow 2
      exact ((h t le_rfl).sub (h 0 zero_le)).sub stronglyMeasurable_const
    · filter_upwards [hB.eval_zero_ae_eq_zero] with ω h
      simp [h]

/-- **Lévy's characterization of Brownian motion** in terms of the quadratic variation: an adapted
real local martingale with almost surely continuous paths which almost surely starts at zero and has
quadratic variation `t` is a Brownian motion relative to the filtration. -/
theorem MeasureTheory.StronglyAdapted.isFilteredPreBrownianReal_of_isQuadraticVariation
    [IsProbabilityMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : StronglyAdapted ℱ M)
    (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) (h0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hMl : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hA : TauCeti.IsQuadraticVariation ℱ P M fun t _ ↦ (t : ℝ)) :
    TauCeti.Probability.IsFilteredPreBrownianReal ℱ M P :=
  hM.isFilteredPreBrownianReal_of_locally_martingale hc h0 hMl
    (by simpa using hA.locally_martingale_norm_sq_sub (hM 0).norm)
