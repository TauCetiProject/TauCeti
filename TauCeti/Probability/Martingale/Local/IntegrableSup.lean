/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Martingale.ClassD
import TauCeti.Probability.Martingale.ContinuousStopping.Submartingale
import TauCeti.Probability.Process.IntegrableSup.Criteria
import TauCeti.Topology.Order.Cadlag

/-!
# Local martingales have locally integrable supremum

For a filtration on which the measure is σ-finite, a local martingale with values in a Banach space
has locally integrable supremum (`TauCeti.HasLocallyIntegrableSup`), and so does a real local
submartingale. The filtration need be neither right-continuous nor complete, and nothing is asked of
the processes besides being a local martingale or a local submartingale.

## Main statements

* `ProbabilityTheory.IsLocalMartingale.hasLocallyIntegrableSup`
* `ProbabilityTheory.IsLocalSubmartingale.hasLocallyIntegrableSup`

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII.
* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter III.

## Provenance

A local martingale having locally integrable supremum is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, where it is used in
`BrownianMotion/Semimartingale/Special.lean`, Copyright (c) 2026 Rémy Degenne, by Rémy Degenne.
That a real local submartingale has locally integrable supremum is also formalized there, in
`BrownianMotion/StochasticIntegral/ClassD.lean`, Copyright (c) 2025 Rémy Degenne, by Rémy Degenne,
with code by nick-kuhn, Yongxi Lin, Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying.
No code was copied.
-/

public section

open Filter MeasureTheory TauCeti
open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E]
  {M : ι → Ω → E}

variable [SigmaFiniteFiltration P 𝓕]

/-- For a filtration on which the measure is σ-finite, a real local submartingale has locally
integrable supremum. The filtration need not be right-continuous. -/
theorem IsLocalSubmartingale.hasLocallyIntegrableSup {X : ι → Ω → ℝ}
    (hX : IsLocalSubmartingale X 𝓕 P) : HasLocallyIntegrableSup X 𝓕 P :=
  Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue
    ((isLocalSubmartingale_iff.1 hX).mono fun _ hY ↦ ⟨hY.1.stronglyAdapted,
      fun ω ↦ (hY.2 ω).isRightContinuous, ae_of_all _ fun ω ↦ (hY.2 ω).biSup_eNorm_lt_top,
      fun _ _ hτ hτT ↦ hY.1.integrable_stoppedValue_of_ae_isRightContinuous
        (ae_of_all _ fun ω ↦ (hY.2 ω).isRightContinuous) hτ (ae_of_all _ fun _ ↦ bot_le)
        (ae_of_all _ hτT)⟩)

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- For a filtration on which the measure is σ-finite, a local martingale with values in a Banach
space has locally integrable supremum. The filtration need not be right-continuous. -/
theorem IsLocalMartingale.hasLocallyIntegrableSup (hM : IsLocalMartingale M 𝓕 P) :
    HasLocallyIntegrableSup M 𝓕 P := by
  refine Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue
    ((isLocalMartingale_iff.1 hM).mono fun Y hY ↦ ⟨hY.1.stronglyAdapted,
      fun ω ↦ (hY.2 ω).isRightContinuous, ae_of_all _ fun ω ↦ (hY.2 ω).biSup_eNorm_lt_top,
      fun τ T hτ hτT ↦ ?_⟩)
  -- Class DL is set up for the Borel σ-algebra of the time set, on which integrability does not
  -- depend.
  let : MeasurableSpace ι := borel ι
  have : BorelSpace ι := ⟨rfl⟩
  exact (hY.1.isClassDL_of_ae_isRightContinuous
    (ae_of_all _ fun ω ↦ (hY.2 ω).isRightContinuous)).integrable_stoppedValue hτ hτT

end ProbabilityTheory
