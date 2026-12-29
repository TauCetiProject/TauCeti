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
import TauCeti.Probability.Process.Progressive

/-!
# Quasimartingales have locally integrable supremum

On a right-continuous filtration with complete trims of a finite measure, in particular under the
usual conditions, a quasimartingale with càdlàg paths and values in a real normed space has locally
integrable supremum.

The values of a quasimartingale at bounded stopping times are integrable
(`TauCeti.Probability.Martingale.Quasimartingale.StoppedValue`), so the criterion of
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
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] {P : Measure Ω}
  [IsFiniteMeasure P]
  [∀ t, (P.trim (ℱ.le t)).IsComplete] [NormedAddCommGroup F] [NormedSpace ℝ F] {X : ι → Ω → F}

/-- On a right-continuous filtration with complete trims of a finite measure, a quasimartingale with
càdlàg paths and values in a real normed space has locally integrable supremum. -/
theorem hasLocallyIntegrableSup (hX : IsQuasimartingale ℱ X P) (hc : ∀ ω, IsCadlag (X · ω)) :
    HasLocallyIntegrableSup X ℱ P := by
  have hrc (ω : Ω) : IsRightContinuous (X · ω) := (hc ω).isRightContinuous
  refine (hX.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hrc).hasLocallyIntegrableSup_of_integrable_stoppedValue (ae_of_all _ hc) fun t τ hτ hτt ↦ ?_
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  exact (hX.stronglyAdapted.integrable_and_integral_norm_stoppedValue_le
    (fun s _ ↦ hX.integrable s) hC hτ (ae_of_all _ hτt)
    (ae_of_all _ fun ω ↦ continuousWithinAt_Ioi_iff_Ici.1 (hrc ω _))).1

end TauCeti.IsQuasimartingale
