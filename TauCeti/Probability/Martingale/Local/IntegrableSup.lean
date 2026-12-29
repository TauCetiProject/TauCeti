/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Martingale.ClassD.IntegrableSup
import TauCeti.Probability.Martingale.ContinuousStopping.Submartingale
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.IntegrableSup
import TauCeti.Probability.Process.Progressive

/-!
# Local martingales have locally integrable supremum

On a right-continuous filtration with complete trims of a finite measure, in particular under the
usual conditions, a local martingale with values in a Banach space has locally integrable supremum,
so it can be localized by martingales with càdlàg paths whose running suprema `⨆ s ≤ t, ‖M s‖ₑ` are
all integrable. This is what one uses to integrate the jumps of a local martingale, and to show that
the local martingale part of a special semimartingale has locally integrable supremum. Real local
submartingales also have locally integrable supremum.

In the other direction, localization can be removed for a strongly adapted local martingale whose
running suprema are integrable
(`MeasureTheory.StronglyAdapted.martingale_of_locally_martingale_of_lintegral_biSup_eNorm_lt_top`).

A local martingale (`ProbabilityTheory.IsLocalMartingale`) is a process which is locally a
martingale with càdlàg paths, and "locally" is Mathlib's `ProbabilityTheory.Locally`: the process is
stopped at `τ n` and multiplied by the indicator of `{⊥ < τ n}`, so nothing is assumed of the
integrability of its initial value. The time index is a conditionally complete linear order with a
least element whose order topology is Polish, for instance `ℝ≥0`, `ℕ` or a compact interval.

## Main statements

* `ProbabilityTheory.IsLocalMartingale.hasLocallyIntegrableSup`: a local martingale has locally
  integrable supremum.
* `ProbabilityTheory.IsLocalMartingale.locally_martingale_isCadlag_hasIntegrableSup`: a local
  martingale is locally a càdlàg martingale with integrable supremum.
* `MeasureTheory.Submartingale.hasLocallyIntegrableSup` and
  `ProbabilityTheory.IsLocalSubmartingale.hasLocallyIntegrableSup`: real càdlàg submartingales and
  real local submartingales have locally integrable supremum.

## Implementation notes

A martingale with right-continuous paths is of class DL, so
`TauCeti.Probability.Martingale.ClassD.IntegrableSup` applies. A real submartingale need not be of
class DL, but its values at bounded stopping times are integrable
(`MeasureTheory.Submartingale.integrable_stoppedValue_of_ae_isRightContinuous`), which is enough.
The local statements follow from the global ones since the processes with integrable supremum form a
stable class.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4–1.5.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §§1c–1e.

## Provenance

The statements on local martingales and local submartingales correspond to results of
brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne. No code was copied; the statements
and proofs here are written from the mathematics.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [PolishSpace ι] [MeasurableSpace ι] [BorelSpace ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] {P : Measure Ω} [IsFiniteMeasure P]
  [∀ t, (P.trim (ℱ.le t)).IsComplete] [NormedAddCommGroup E]

namespace ProbabilityTheory.IsLocalMartingale

variable [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E}

/-- **Local martingales have locally integrable supremum**, on a right-continuous filtration with
complete trims of a finite measure. -/
theorem hasLocallyIntegrableSup (hX : IsLocalMartingale X ℱ P) : HasLocallyIntegrableSup X ℱ P :=
  hasLocallyIntegrableSup_of_locally_isClassDL <| (isLocalMartingale_iff.1 hX).mono fun Y hY ↦ by
    have hrc (ω : Ω) : IsRightContinuous (Y · ω) := (hY.2 ω).isRightContinuous
    exact ⟨hY.1.isClassDL_of_ae_isRightContinuous (ae_of_all _ hrc),
      hY.1.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hrc, ae_of_all _ hY.2⟩

/-- On a right-continuous filtration with complete trims of a finite measure, a local martingale is
locally a martingale with càdlàg paths and integrable supremum. -/
theorem locally_martingale_isCadlag_hasIntegrableSup (hX : IsLocalMartingale X ℱ P) :
    Locally (fun Y ↦ (Martingale Y ℱ P ∧ ∀ ω, IsCadlag (Y · ω)) ∧ HasIntegrableSup Y P) ℱ X P :=
  (ℱ.isStable_martingale_isCadlag.locally_and_iff (ℱ.isStable_hasIntegrableSup P)).2
    ⟨isLocalMartingale_iff.1 hX, hasLocallyIntegrableSup_iff.1 hX.hasLocallyIntegrableSup⟩

end ProbabilityTheory.IsLocalMartingale

variable {X : ι → Ω → ℝ}

/-- On a right-continuous filtration with complete trims of a finite measure, a real submartingale
with càdlàg paths has locally integrable supremum. -/
theorem MeasureTheory.Submartingale.hasLocallyIntegrableSup (hX : Submartingale X ℱ P)
    (hc : ∀ ω, IsCadlag (X · ω)) : HasLocallyIntegrableSup X ℱ P := by
  have hrc (ω : Ω) : IsRightContinuous (X · ω) := (hc ω).isRightContinuous
  exact (hX.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hrc).hasLocallyIntegrableSup_of_integrable_stoppedValue (ae_of_all _ hc) fun _ _ hτ hτt ↦
      hX.integrable_stoppedValue_of_ae_isRightContinuous (ae_of_all _ hrc) hτ
        (ae_of_all _ fun _ ↦ bot_le) (ae_of_all _ hτt)

/-- **Real local submartingales have locally integrable supremum**, on a right-continuous filtration
with complete trims of a finite measure. -/
theorem ProbabilityTheory.IsLocalSubmartingale.hasLocallyIntegrableSup
    (hX : IsLocalSubmartingale X ℱ P) : HasLocallyIntegrableSup X ℱ P :=
  hasLocallyIntegrableSup_iff.2 <| (ℱ.isStable_hasIntegrableSup P).locally_induction'
    (fun _ hY ↦ hasLocallyIntegrableSup_iff.1 (hY.1.hasLocallyIntegrableSup hY.2))
    (isLocalSubmartingale_iff.1 hX)
