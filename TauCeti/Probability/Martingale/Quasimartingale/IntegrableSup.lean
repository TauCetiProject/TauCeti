/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.Quasimartingale.Basic
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Martingale.Quasimartingale.StoppedValue
import TauCeti.Probability.Process.LocalProperty.IntegrableSup

/-!
# Quasimartingales have locally integrable supremum

For a measure which is σ-finite on the initial σ-algebra, a quasimartingale with càdlàg paths and
values in a real normed space has locally integrable supremum. The filtration need be neither
right-continuous nor complete.

The values of a càdlàg quasimartingale at bounded stopping times are integrable
(`TauCeti.Probability.Martingale.Quasimartingale.StoppedValue`), so the criterion for strongly
adapted processes with right-continuous locally bounded paths of
`TauCeti.Probability.Process.LocalProperty.IntegrableSup` applies.

## Main statements

* `TauCeti.IsQuasimartingale.hasLocallyIntegrableSup`: a càdlàg quasimartingale has locally
  integrable supremum.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §10.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter VIII, §2.
-/

public section

open MeasureTheory

namespace TauCeti.IsQuasimartingale

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} {P : Measure Ω}
  [SigmaFinite (P.trim (ℱ.le ⊥))] [NormedAddCommGroup F] [NormedSpace ℝ F] {X : ι → Ω → F}

/-- For a measure which is σ-finite on the initial σ-algebra, a quasimartingale with càdlàg paths
and values in a real normed space has locally integrable supremum. The filtration need not be
right-continuous. -/
theorem hasLocallyIntegrableSup (hX : IsQuasimartingale ℱ X P) (hc : ∀ ω, IsCadlag (X · ω)) :
    HasLocallyIntegrableSup X ℱ P := by
  refine hX.stronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue
    (fun ω ↦ (hc ω).isRightContinuous) (ae_of_all _ fun ω _ ↦
      (isBounded_image_of_isCadlag_of_isCompact ((hc ω).continuous_comp continuous_norm)
        isCompact_Icc).bddAbove) fun t τ hτ hτt ↦ ?_
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  exact (hX.stronglyAdapted.integrable_and_integral_norm_stoppedValue_le
    (fun s _ ↦ hX.integrable s) hC hτ (ae_of_all _ hτt)
    (ae_of_all _ fun ω ↦ continuousWithinAt_Ioi_iff_Ici.1 ((hc ω).isRightContinuous _))).1

end TauCeti.IsQuasimartingale
