/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.Probability.Martingale.CountableStopping.Submartingale
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.IntegrableSup
import TauCeti.Probability.Process.Progressive

/-!
# Local martingales have locally integrable supremum

On a filtration satisfying the usual conditions, a local martingale with values in a Banach space
has locally integrable supremum, so it can be localized by martingales with càdlàg paths whose
running suprema `⨆ s ≤ t, ‖M s‖ₑ` are all integrable. This is what one uses to integrate the jumps
of a local martingale, and to show that the local martingale part of a special semimartingale has
locally integrable supremum. Real local submartingales, and processes which are locally strongly
progressive, càdlàg and of class DL, also have locally integrable supremum.

In the other direction, localization can be removed when the running suprema are integrable: a
strongly adapted process with almost surely right-continuous paths, which is locally a martingale
and such that `⨆ s ≤ t, ‖M s‖ₑ` has finite integral for every `t`, is a martingale.

A local martingale (`ProbabilityTheory.IsLocalMartingale`) is a process which is locally a
martingale with càdlàg paths, and "locally" is Mathlib's `ProbabilityTheory.Locally`: the process is
stopped at `τ n` and multiplied by the indicator of `{⊥ < τ n}`, so nothing is assumed of the
integrability of its initial value. The time index is a conditionally complete linear order with a
least element whose order topology is Polish, for instance `ℝ≥0`, `ℕ` or a compact interval, and the
measure is finite. The result which removes localization needs less.

## Main statements

* `TauCeti.IsClassDL.hasLocallyIntegrableSup` and
  `TauCeti.hasLocallyIntegrableSup_of_locally_isClassDL`: strongly progressive càdlàg processes of
  class DL, or processes which are locally so, have locally integrable supremum.
* `ProbabilityTheory.IsLocalMartingale.hasLocallyIntegrableSup`: a local martingale has locally
  integrable supremum.
* `ProbabilityTheory.IsLocalMartingale.locally_martingale_isCadlag_hasIntegrableSup`: a local
  martingale is locally a càdlàg martingale with integrable supremum.
* `MeasureTheory.Submartingale.hasLocallyIntegrableSup` and
  `ProbabilityTheory.IsLocalSubmartingale.hasLocallyIntegrableSup`: real càdlàg submartingales and
  real local submartingales have locally integrable supremum.
* `MeasureTheory.StronglyAdapted.martingale_of_locally_martingale_of_lintegral_biSup_eNorm_lt_top`:
  a strongly adapted process with almost surely right-continuous paths, which is locally a
  martingale and whose running suprema have finite integral, is a martingale.

## Implementation notes

A martingale with right-continuous paths is of class DL, so its values at bounded stopping times are
integrable, and `TauCeti.Probability.Process.LocalProperty.IntegrableSup` applies. A real
submartingale need not be of class DL, but its values at the stopping times `ρ ≤ t` with finitely
many values satisfy `E|X_ρ| ≤ 2 E[X_t⁺] - E[X_⊥]`, which is enough. The local statements follow from
the global ones since the processes with integrable supremum form a stable class.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4–1.5.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §§1c–1e.

## Provenance

The statements on class DL, local martingales and local submartingales correspond to results of
brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne. No code was copied; the statements
and proofs here are written from the mathematics.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal

section UsualConditions

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [PolishSpace ι] [MeasurableSpace ι] [BorelSpace ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] {P : Measure Ω} [IsFiniteMeasure P] [ℱ.IsComplete P]
  [NormedAddCommGroup E]

namespace TauCeti

variable {X : ι → Ω → E}

/-- On a filtration satisfying the usual conditions, a strongly progressive process of class DL
with almost surely càdlàg paths has locally integrable supremum. -/
theorem IsClassDL.hasLocallyIntegrableSup (h : IsClassDL X ℱ P) (hX : IsStronglyProgressive ℱ X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) : HasLocallyIntegrableSup X ℱ P :=
  hX.hasLocallyIntegrableSup_of_integrable_stoppedValue hc fun _ _ hτ hτt ↦
    h.integrable_stoppedValue hτ hτt

/-- On a filtration satisfying the usual conditions, if a process is locally a strongly progressive
process of class DL with almost surely càdlàg paths, then it has locally integrable supremum. -/
theorem hasLocallyIntegrableSup_of_locally_isClassDL
    (hX : Locally (fun Y ↦ IsClassDL Y ℱ P ∧ IsStronglyProgressive ℱ Y ∧
      ∀ᵐ ω ∂P, IsCadlag (Y · ω)) ℱ X P) : HasLocallyIntegrableSup X ℱ P :=
  hasLocallyIntegrableSup_iff.2 <| (ℱ.isStable_hasIntegrableSup P).locally_induction'
    (fun _ hY ↦ hasLocallyIntegrableSup_iff.1 (hY.1.hasLocallyIntegrableSup hY.2.1 hY.2.2)) hX

end TauCeti

namespace ProbabilityTheory.IsLocalMartingale

variable [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E}

/-- **Local martingales have locally integrable supremum**, on a filtration satisfying the usual
conditions. -/
theorem hasLocallyIntegrableSup (hX : IsLocalMartingale X ℱ P) : HasLocallyIntegrableSup X ℱ P :=
  hasLocallyIntegrableSup_of_locally_isClassDL <| (isLocalMartingale_iff.1 hX).mono fun Y hY ↦ by
    have hrc (ω : Ω) : IsRightContinuous (Y · ω) := (hY.2 ω).isRightContinuous
    exact ⟨hY.1.isClassDL_of_ae_isRightContinuous (ae_of_all _ hrc),
      hY.1.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hrc, ae_of_all _ hY.2⟩

/-- On a filtration satisfying the usual conditions, a local martingale is locally a martingale with
càdlàg paths and integrable supremum. -/
theorem locally_martingale_isCadlag_hasIntegrableSup (hX : IsLocalMartingale X ℱ P) :
    Locally (fun Y ↦ (Martingale Y ℱ P ∧ ∀ ω, IsCadlag (Y · ω)) ∧ HasIntegrableSup Y P) ℱ X P :=
  (ℱ.isStable_martingale_isCadlag.locally_and_iff (ℱ.isStable_hasIntegrableSup P)).2
    ⟨isLocalMartingale_iff.1 hX, hasLocallyIntegrableSup_iff.1 hX.hasLocallyIntegrableSup⟩

end ProbabilityTheory.IsLocalMartingale

variable {X : ι → Ω → ℝ}

/-- On a filtration satisfying the usual conditions, a real submartingale with càdlàg paths has
locally integrable supremum. -/
theorem MeasureTheory.Submartingale.hasLocallyIntegrableSup (hX : Submartingale X ℱ P)
    (hc : ∀ ω, IsCadlag (X · ω)) : HasLocallyIntegrableSup X ℱ P := by
  refine (hX.stronglyAdapted.isStronglyProgressive_of_isRightContinuous fun ω ↦
    (hc ω).isRightContinuous).hasLocallyIntegrableSup_of_forall_finite_range
    (ae_of_all _ hc) fun t ↦ ⟨.ofReal (2 * ∫ ω, (X t ω)⁺ ∂P - ∫ ω, X ⊥ ω ∂P),
      ENNReal.ofReal_lt_top, fun ρ hρ hfin hρt ↦ ?_⟩
  exact hX.lintegral_eNorm_stoppedValue_le_of_countable_range hρ hfin.countable
    (ae_of_all _ fun _ ↦ bot_le) (ae_of_all _ hρt)

/-- **Real local submartingales have locally integrable supremum**, on a filtration satisfying the
usual conditions. -/
theorem ProbabilityTheory.IsLocalSubmartingale.hasLocallyIntegrableSup
    (hX : IsLocalSubmartingale X ℱ P) : HasLocallyIntegrableSup X ℱ P :=
  hasLocallyIntegrableSup_iff.2 <| (ℱ.isStable_hasIntegrableSup P).locally_induction'
    (fun _ hY ↦ hasLocallyIntegrableSup_iff.1 (hY.1.hasLocallyIntegrableSup hY.2))
    (isLocalSubmartingale_iff.1 hX)

end UsualConditions

namespace MeasureTheory

/-- **Removing localization.** A strongly adapted process with almost surely right-continuous
paths which is locally a martingale, and for which `⨆ s ≤ t, ‖X s‖ₑ` has finite integral for every
`t`, is a martingale. -/
theorem StronglyAdapted.martingale_of_locally_martingale_of_lintegral_biSup_eNorm_lt_top
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : ι → Ω → E} (hX : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hloc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P)
    (hsup : ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖X s ω‖ₑ ∂P < ∞) : Martingale X ℱ P := by
  have hmeas (t : ι) : AEMeasurable (fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) P :=
    aemeasurable_iSup_le_eNorm (fun s _ ↦ ((hX s).mono (ℱ.le s)).aestronglyMeasurable.eNorm)
      (hc.mono fun ω hω s _ ↦ hω s)
  refine hX.martingale_of_locally_martingale_of_dominated hloc fun t ↦
    ⟨fun ω ↦ (⨆ s ≤ t, ‖X s ω‖ₑ).toReal,
      integrable_toReal_of_lintegral_ne_top (hmeas t) (hsup t).ne, ?_⟩
  filter_upwards [ae_lt_top' (hmeas t) (hsup t).ne] with ω hω s hs
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hω.ne (le_iSup₂_of_le s hs le_rfl)

end MeasureTheory
