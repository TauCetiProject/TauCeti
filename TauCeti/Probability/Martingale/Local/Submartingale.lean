/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Martingale.ContinuousStopping.Submartingale
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.Progressive

/-!
# Stopping and adding local submartingales

On a finite measure space, the real submartingales whose every path is càdlàg form a stable class:
if `X` is one of them and `τ` is a stopping time, then so is `1_{τ > ⊥} X^τ`. This is optional
sampling for right-continuous submartingales, in the form used for localization. The filtration need
be neither complete nor right-continuous, and the time index is any linear order with a least
element and a second-countable order topology.

It follows that local submartingales can be stopped, and that two of them can be localized along
the same stopping times, so that their sum is a local submartingale. As a local martingale is a
local submartingale (`ProbabilityTheory.IsLocalMartingale.isLocalSubmartingale`), this includes the
sum of a local submartingale and a local martingale.

## Main statements

* `MeasureTheory.Filtration.isStable_submartingale_isCadlag`: the real submartingales with càdlàg
  paths are stable under stopping.
* `ProbabilityTheory.IsLocalSubmartingale.stopIndicator`: a stopped local submartingale is a local
  submartingale.
* `ProbabilityTheory.IsLocalSubmartingale.add`, `ProbabilityTheory.IsLocalSubmartingale.const_smul`:
  local submartingales are closed under sums and nonnegative multiples.

## Provenance

The stability of submartingales with càdlàg paths is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/StochasticIntegral/LocalMartingale.lean` by Rémy Degenne, with code by Kexing Ying
and Etienne Marion. No code was copied.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII.
-/

public section

open MeasureTheory ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- On a finite measure space, the real submartingales whose every path is càdlàg are stable under
indicator-stopping, for an arbitrary filtration. -/
theorem MeasureTheory.Filtration.isStable_submartingale_isCadlag [SecondCountableTopology ι]
    [IsFiniteMeasure P] (𝓕 : Filtration ι mΩ) :
    IsStable 𝓕 fun X : ι → Ω → ℝ ↦ Submartingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω) := by
  borelize ι
  refine isStable_iff_stopIndicator.2 fun X ⟨hX, hc⟩ τ hτ ↦ ?_
  have hr (ω : Ω) : _root_.IsRightContinuous (X · ω) := (hc ω).isRightContinuous
  exact ⟨hX.stopIndicator_of_ae_isRightContinuous
      (hX.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hr) (ae_of_all _ hr) hτ,
    isStable_iff_stopIndicator.1 𝓕.isStable_isCadlag X hc τ hτ⟩

namespace ProbabilityTheory.IsLocalSubmartingale

variable {𝓕 : Filtration ι mΩ}

/-- A nonnegative multiple of a local submartingale with values in an ordered Banach space is a
local submartingale. -/
protected theorem const_smul {E : Type*} [NormedAddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [NormedSpace ℝ E] [CompleteSpace E] [IsOrderedModule ℝ E]
    {X : ι → Ω → E} (hX : IsLocalSubmartingale X 𝓕 P) {c : ℝ} (hc : 0 ≤ c) :
    IsLocalSubmartingale (c • X) 𝓕 P :=
  isLocalSubmartingale_iff.2 <| Locally.map (isLocalSubmartingale_iff.1 hX) (c • ·) (smul_zero c)
    fun _ h ↦ ⟨h.1.smul_nonneg hc, fun ω ↦ (h.2 ω).continuous_comp (continuous_const_smul c)⟩

variable {X Y : ι → Ω → ℝ} [SecondCountableTopology ι] [IsFiniteMeasure P]

/-- If `X` is a real local submartingale and `τ` is a stopping time, then `1_{τ > ⊥} X^τ` is a local
submartingale. The process `X` need not be adapted. -/
protected theorem stopIndicator (hX : IsLocalSubmartingale X 𝓕 P) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) : IsLocalSubmartingale (stopIndicator τ X) 𝓕 P :=
  isLocalSubmartingale_iff.2 <| isStable_iff_stopIndicator.1
    𝓕.isStable_submartingale_isCadlag.locally X (isLocalSubmartingale_iff.1 hX) τ hτ

/-- The sum of two real local submartingales is a local submartingale. In particular, so is the sum
of a local submartingale and a local martingale. -/
protected theorem add (hX : IsLocalSubmartingale X 𝓕 P) (hY : IsLocalSubmartingale Y 𝓕 P) :
    IsLocalSubmartingale (X + Y) 𝓕 P :=
  isLocalSubmartingale_iff.2 <| Locally.map₂ 𝓕.isStable_submartingale_isCadlag
    𝓕.isStable_submartingale_isCadlag (isLocalSubmartingale_iff.1 hX)
    (isLocalSubmartingale_iff.1 hY) (· + ·) (add_zero 0)
    fun _ _ h h' ↦ ⟨h.1.add h'.1, fun ω ↦ (h.2 ω).add (h'.2 ω)⟩

end ProbabilityTheory.IsLocalSubmartingale
