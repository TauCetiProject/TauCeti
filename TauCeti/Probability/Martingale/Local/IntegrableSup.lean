/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.Probability.Martingale.ClassD
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.CountableStopping.Submartingale
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.IntegrableSup
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StopIndicator

/-!
# Local martingales have locally integrable supremum

Let `M` be a local martingale with values in a Banach space, on a filtration satisfying the usual
conditions. This file proves that `M` can be localized by martingales with càdlàg paths whose
running suprema `⨆ s ≤ t, ‖M s‖ₑ` are all integrable. This is what one uses to integrate the jumps
of a local martingale, and to show that the local martingale part of a special semimartingale has
locally integrable supremum. The same conclusion on the running supremum holds for real local
submartingales, and for processes which are locally of class DL.

In the other direction, localization can be removed when the running suprema are integrable: a
strongly adapted right-continuous local martingale `M` such that `⨆ s ≤ t, ‖M s‖ₑ` is integrable for
every `t` is a martingale.

"Locally" is Mathlib's `ProbabilityTheory.Locally`: the process is stopped at `τ n` and multiplied
by the indicator of `{⊥ < τ n}`, so nothing is assumed of the integrability of the initial value of
a local martingale. The time index is a conditionally complete linear order with a least element
whose order topology is Polish, for instance `ℝ≥0`, `ℕ` or a compact interval. The measure is
finite.

## Main statements

* `TauCeti.IsClassDL.locally_lintegral_biSup_eNorm_lt_top` and
  `ProbabilityTheory.Locally.lintegral_biSup_eNorm_lt_top_of_isClassDL`: strongly progressive
  càdlàg processes of class DL, or locally of class DL, have locally integrable supremum.
* `MeasureTheory.Martingale.locally_martingale_isCadlag_lintegral_biSup_eNorm_lt_top` and
  `ProbabilityTheory.Locally.martingale_isCadlag_lintegral_biSup_eNorm_lt_top`: a càdlàg martingale,
  or local martingale, is locally a càdlàg martingale with integrable running suprema.
* `MeasureTheory.Submartingale.locally_lintegral_biSup_eNorm_lt_top` and
  `ProbabilityTheory.Locally.lintegral_biSup_eNorm_lt_top_of_submartingale`: real càdlàg
  submartingales and local submartingales have locally integrable supremum.
* `MeasureTheory.StronglyAdapted.martingale_of_locally_martingale_of_lintegral_biSup_eNorm_lt_top`:
  a local martingale with integrable running suprema is a martingale.

## Implementation notes

A martingale with right-continuous paths is of class DL, so its values at bounded stopping times are
integrable, and `TauCeti.Probability.Process.LocalProperty.IntegrableSup` applies. A real
submartingale need not be of class DL, but its values at the stopping times `ρ ≤ t` with finitely
many values satisfy `E|X_ρ| ≤ 2 E[X_t⁺] - E[X_⊥]`, which is enough. The local statements follow from
the global ones since the classes are stable.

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

open Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti.IsClassDL

open _root_.MeasureTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  [StandardBorelSpace ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous]
  {P : Measure Ω} [IsFiniteMeasure P] [ℱ.IsComplete P] [NormedAddCommGroup E] {X : ι → Ω → E}

/-- On a filtration satisfying the usual conditions, a strongly progressive process of class DL
with almost surely càdlàg paths has locally integrable supremum: `⨆ s ≤ t, ‖X s‖ₑ` has locally a
finite integral for every `t`. -/
theorem locally_lintegral_biSup_eNorm_lt_top (h : IsClassDL X ℱ P)
    (hX : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    Locally (fun Y ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞) ℱ X P :=
  hX.locally_lintegral_biSup_eNorm_lt_top_of_stoppedValue hc fun _ _ hτ hτt ↦
    (h.integrable_stoppedValue hτ hτt).hasFiniteIntegral

/-- On a filtration satisfying the usual conditions, if a process is locally a strongly progressive
process of class DL with almost surely càdlàg paths, then it has locally integrable supremum. -/
theorem _root_.ProbabilityTheory.Locally.lintegral_biSup_eNorm_lt_top_of_isClassDL
    (hX : Locally (fun Y ↦ IsClassDL Y ℱ P ∧ IsStronglyProgressive ℱ Y ∧
      ∀ᵐ ω ∂P, IsCadlag (Y · ω)) ℱ X P) :
    Locally (fun Y ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞) ℱ X P :=
  (ℱ.isStable_lintegral_biSup_eNorm_lt_top P).locally_induction'
    (fun _ hY ↦ hY.1.locally_lintegral_biSup_eNorm_lt_top hY.2.1 hY.2.2) hX

end TauCeti.IsClassDL

namespace MeasureTheory

section Stability

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : ι → Ω → E}

/-- The martingales with càdlàg paths such that `⨆ s ≤ t, ‖X s‖ₑ` has finite integral for every
`t` form a stable class. -/
private theorem isStable_martingale_isCadlag_lintegral (ℱ : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsStable ℱ fun X : ι → Ω → E ↦ Martingale X ℱ P ∧ (∀ ω, IsCadlag (X · ω)) ∧
      ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖X s ω‖ₑ ∂P < ∞ := by
  borelize ι
  refine isStable_iff_stopIndicator.2 fun X ⟨hX, hc, hsup⟩ τ hτ ↦ ⟨?_, ?_, ?_⟩
  · exact hX.stopIndicator (hX.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hc ω).isRightContinuous) (ae_of_all _ fun ω ↦ (hc ω).isRightContinuous) hτ
  · exact isStable_iff_stopIndicator.1 ℱ.isStable_isCadlag X hc τ hτ
  · exact isStable_iff_stopIndicator.1 (ℱ.isStable_lintegral_biSup_eNorm_lt_top P) X hsup τ hτ

/-- **Removing localization.** A strongly adapted process with almost surely right-continuous
paths which is locally a martingale, and for which `⨆ s ≤ t, ‖X s‖ₑ` has finite integral for every
`t`, is a martingale. -/
theorem StronglyAdapted.martingale_of_locally_martingale_of_lintegral_biSup_eNorm_lt_top
    (hX : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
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

end Stability

section Local

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  [ℱ.IsRightContinuous] {P : Measure Ω} [IsFiniteMeasure P] [ℱ.IsComplete P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E}

/-- On a filtration satisfying the usual conditions, a martingale with càdlàg paths is locally a
martingale with càdlàg paths such that `⨆ s ≤ t, ‖X s‖ₑ` has finite integral for every `t`. -/
theorem Martingale.locally_martingale_isCadlag_lintegral_biSup_eNorm_lt_top
    (hX : Martingale X ℱ P) (hc : ∀ ω, IsCadlag (X · ω)) :
    Locally (fun Y ↦ Martingale Y ℱ P ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞) ℱ X P := by
  borelize ι
  have hrc (ω : Ω) : IsRightContinuous (X · ω) := (hc ω).isRightContinuous
  have hprog := hX.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hrc
  obtain ⟨τ, hτ, hsup⟩ := locally_iff_stopIndicator.1 <|
    (hX.isClassDL_of_ae_isRightContinuous (ae_of_all _ hrc)).locally_lintegral_biSup_eNorm_lt_top
      hprog (ae_of_all _ hc)
  exact locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦
    ⟨hX.stopIndicator hprog (ae_of_all _ hrc) (hτ.isStoppingTime n),
      isStable_iff_stopIndicator.1 ℱ.isStable_isCadlag X hc _ (hτ.isStoppingTime n), hsup n⟩⟩

/-- **Local martingales have locally integrable supremum.** On a filtration satisfying the usual
conditions, a process which is locally a martingale with càdlàg paths is locally a martingale `Y`
with càdlàg paths such that `⨆ s ≤ t, ‖Y s‖ₑ` has finite integral for every `t`. -/
theorem _root_.ProbabilityTheory.Locally.martingale_isCadlag_lintegral_biSup_eNorm_lt_top
    (hX : Locally (fun Y ↦ Martingale Y ℱ P ∧ ∀ ω, IsCadlag (Y · ω)) ℱ X P) :
    Locally (fun Y ↦ Martingale Y ℱ P ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞) ℱ X P :=
  (isStable_martingale_isCadlag_lintegral ℱ P).locally_induction'
    (fun _ hY ↦ hY.1.locally_martingale_isCadlag_lintegral_biSup_eNorm_lt_top hY.2) hX

end Local

section Real

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  [ℱ.IsRightContinuous] {P : Measure Ω} [IsFiniteMeasure P] [ℱ.IsComplete P] {X : ι → Ω → ℝ}

/-- On a filtration satisfying the usual conditions, a real submartingale with càdlàg paths has
locally integrable supremum: `⨆ s ≤ t, ‖X s‖ₑ` has locally a finite integral for every `t`. -/
theorem Submartingale.locally_lintegral_biSup_eNorm_lt_top (hX : Submartingale X ℱ P)
    (hc : ∀ ω, IsCadlag (X · ω)) :
    Locally (fun Y ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞) ℱ X P := by
  borelize ι
  refine (hX.stronglyAdapted.isStronglyProgressive_of_isRightContinuous fun ω ↦
    (hc ω).isRightContinuous).locally_lintegral_biSup_eNorm_lt_top_of_forall_finite_range
    (ae_of_all _ hc) fun t ↦ ⟨.ofReal (2 * ∫ ω, (X t ω)⁺ ∂P - ∫ ω, X ⊥ ω ∂P),
      ENNReal.ofReal_lt_top, fun ρ hρ hfin hρt ↦ ?_⟩
  exact hX.lintegral_eNorm_stoppedValue_le_of_countable_range hρ hfin.countable
    (ae_of_all _ fun _ ↦ bot_le) (ae_of_all _ hρt)

/-- **Local submartingales have locally integrable supremum.** On a filtration satisfying the usual
conditions, if a real process is locally a submartingale with càdlàg paths, then
`⨆ s ≤ t, ‖X s‖ₑ` has locally a finite integral for every `t`. -/
theorem _root_.ProbabilityTheory.Locally.lintegral_biSup_eNorm_lt_top_of_submartingale
    (hX : Locally (fun Y ↦ Submartingale Y ℱ P ∧ ∀ ω, IsCadlag (Y · ω)) ℱ X P) :
    Locally (fun Y ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞) ℱ X P :=
  (ℱ.isStable_lintegral_biSup_eNorm_lt_top P).locally_induction'
    (fun _ hY ↦ hY.1.locally_lintegral_biSup_eNorm_lt_top hY.2) hX

end Real

end MeasureTheory
