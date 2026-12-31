/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ClassD
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.IntegrableSup

/-!
# Processes of class DL have locally integrable supremum

Let the filtration be right-continuous with complete trims, in particular under the usual
conditions, and let the measure be σ-finite on the initial σ-algebra. Then a strongly progressive
process of class DL with almost surely càdlàg paths has locally integrable supremum: its values at
bounded stopping times are integrable, so the criterion for strongly progressive processes of
`TauCeti.Probability.Process.LocalProperty.IntegrableSup` applies. The same holds for a process
which is locally of this form, since the processes with integrable supremum form a stable class.

The time index is a conditionally complete linear order with a least element whose order topology is
second countable, for instance `ℝ≥0`, `ℕ` or a compact interval. In the other direction, a locally
strongly progressive process with locally integrable supremum is locally of class DL
(`TauCeti.HasLocallyIntegrableSup.locally_isClassDL`).

## Main statements

* `TauCeti.IsClassDL.hasLocallyIntegrableSup`: a strongly progressive càdlàg process of class DL has
  locally integrable supremum.
* `TauCeti.hasLocallyIntegrableSup_of_locally_isClassDL`: a process which is locally strongly
  progressive, càdlàg and of class DL has locally integrable supremum.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §1.

## Provenance

The statements correspond to results of brownian-motion
(https://github.com/RemyDegenne/brownian-motion, commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`,
Apache 2.0), file `BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne. No code was
copied; the statements and proofs here are written from the mathematics.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] {P : Measure Ω}
  [SigmaFinite (P.trim (ℱ.le ⊥))] [∀ t, (P.trim (ℱ.le t)).IsComplete] [NormedAddCommGroup E]
  {X : ι → Ω → E}

/-- On a right-continuous filtration with complete trims of a measure which is σ-finite on the
initial σ-algebra, a strongly progressive process of class DL with almost surely càdlàg paths has
locally integrable supremum. -/
theorem IsClassDL.hasLocallyIntegrableSup (h : IsClassDL X ℱ P) (hX : IsStronglyProgressive ℱ X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) : HasLocallyIntegrableSup X ℱ P :=
  hX.hasLocallyIntegrableSup_of_integrable_stoppedValue hc fun _ _ hτ hτt ↦
    h.integrable_stoppedValue hτ hτt

/-- On a right-continuous filtration with complete trims of a measure which is σ-finite on the
initial σ-algebra, if a process is locally a strongly progressive process of class DL with almost
surely càdlàg paths, then it has locally integrable supremum. -/
theorem hasLocallyIntegrableSup_of_locally_isClassDL
    (hX : Locally (fun Y ↦ IsClassDL Y ℱ P ∧ IsStronglyProgressive ℱ Y ∧
      ∀ᵐ ω ∂P, IsCadlag (Y · ω)) ℱ X P) : HasLocallyIntegrableSup X ℱ P :=
  have : SigmaFinite P := .of_trim (ℱ.le ⊥)
  hasLocallyIntegrableSup_iff.2 <| (ℱ.isStable_hasIntegrableSup P).locally_induction'
    (fun _ hY ↦ hasLocallyIntegrableSup_iff.1 (hY.1.hasLocallyIntegrableSup hY.2.1 hY.2.2)) hX

end TauCeti
