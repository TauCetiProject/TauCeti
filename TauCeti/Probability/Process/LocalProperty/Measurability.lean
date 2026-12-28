/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Probability.Process.AEStronglyAdapted
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# Predictable and adapted processes under localization

If `X` is a strongly predictable process and `τ` is a stopping time, then the stopped process
`1_{τ > ⊥} X^τ` (`MeasureTheory.stopIndicator τ X`) is strongly predictable, for every filtration
and without any regularity of the paths. So a predictable process can be localized together with any
other property, as in the decomposition of a local submartingale into a local martingale and a
predictable increasing process. For adapted processes the corresponding statement
`MeasureTheory.StronglyAdapted.stopIndicator` assumes that the paths are right-continuous.

Conversely, a process with values in a pseudometrizable space which is locally strongly predictable
is indistinguishable from a strongly predictable process. The process itself need not be
predictable, even on a complete filtration, since its paths are arbitrary on a null set, where they
may be nonmeasurable functions of time.
Adaptedness only involves one time at once, so on a complete filtration a locally adapted process
with values in a second-countable pseudometrizable space is adapted.

## Main statements

* `MeasureTheory.IsStronglyPredictable.stopIndicator`,
  `MeasureTheory.Filtration.isStable_isStronglyPredictable`: the strongly predictable processes form
  a stable class.
* `ProbabilityTheory.Locally.exists_isStronglyPredictable_indist`: a locally strongly predictable
  process with values in a pseudometrizable space is indistinguishable from a strongly predictable
  process.
* `ProbabilityTheory.locally_isStronglyPredictable_iff`: on a complete filtration, this
  characterizes the locally strongly predictable processes with values in a pseudometrizable space.
* `ProbabilityTheory.locally_stronglyAdapted_iff`: on a complete filtration, a process with values
  in a second-countable pseudometrizable space is locally adapted if and only if it is adapted.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapters III and VII.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §§1d and 2a.

## Provenance

The statements of `MeasureTheory.Filtration.isStable_isStronglyPredictable` and of the direct
implication in `ProbabilityTheory.locally_stronglyAdapted_iff` follow
`isStable_isStronglyPredictable` and `stronglyAdapted_of_locally` in brownian-motion
(https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/Locally.lean`, by Rémy Degenne and Kexing Ying. No code was
copied.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [TopologicalSpace E] [Zero E]
  {X : ι → Ω → E}

namespace MeasureTheory

/-! ### Stopping -/

section Stopping

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

/-- If `X` is strongly predictable, then so is `stopIndicator τ X`, for every stopping time `τ`. No
regularity of the paths is needed. -/
protected theorem IsStronglyPredictable.stopIndicator (hX : IsStronglyPredictable 𝓕 X)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (stopIndicator τ X) := by
  rw [stopIndicator_eq_indicator']
  exact (hX.stoppedProcess hτ).indicator_of_bot (hτ.measurableSet_gt ⊥)

/-- The strongly predictable processes form a stable class. -/
theorem Filtration.isStable_isStronglyPredictable (𝓕 : Filtration ι mΩ) :
    IsStable 𝓕 (IsStronglyPredictable (E := E) 𝓕) :=
  isStable_iff_stopIndicator.2 fun _ hX _ hτ ↦ hX.stopIndicator hτ

end Stopping

end MeasureTheory

/-! ### Locally predictable and locally adapted processes -/

namespace ProbabilityTheory

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {𝓕 : Filtration ι mΩ}

/-- A process with values in a pseudometrizable space which is locally strongly predictable is
indistinguishable from a strongly predictable process. The filtration need not be complete.

This is the analogue for the predictable σ-algebra on `ι × Ω` of
`ProbabilityTheory.Locally.exists_stronglyAdapted_ae_eq`, which uses the σ-algebra `𝓕 t` at each
time `t`. -/
theorem Locally.exists_isStronglyPredictable_indist [PseudoMetrizableSpace E]
    (hX : Locally (IsStronglyPredictable 𝓕) 𝓕 X P) :
    ∃ Y : ι → Ω → E, IsStronglyPredictable 𝓕 Y ∧ X ≡ᵐ[P] Y := by
  obtain ⟨Y, hY, hYX⟩ := exists_stronglyMeasurable_eq_of_eventually_eq hX.stopIndicator_localSeq
  refine ⟨fun t ω ↦ Y (t, ω), hY, ?_⟩
  filter_upwards [hX.isLocalizingSequence_localSeq.toIsPreLocalizingSequence
    |>.ae_eventually_eqOn_stopIndicator (X := X)] with ω hω t
  exact (hYX (t, ω) _ ((hω t).mono fun n hn ↦ hn self_mem_Iic)).symm

/-- On a complete filtration, a process with values in a pseudometrizable space is locally strongly
predictable if and only if it is indistinguishable from a strongly predictable process. -/
theorem locally_isStronglyPredictable_iff [PseudoMetrizableSpace E] [𝓕.IsComplete P] :
    Locally (IsStronglyPredictable 𝓕) 𝓕 X P ↔
      ∃ Y : ι → Ω → E, IsStronglyPredictable 𝓕 Y ∧ X ≡ᵐ[P] Y := by
  refine ⟨fun hX ↦ hX.exists_isStronglyPredictable_indist, ?_⟩
  rintro ⟨Y, hY, hXY⟩
  -- Localize by the event on which the paths of `X` and `Y` agree.
  have hG : MeasurableSet[𝓕 ⊥] {ω | ∀ t, X t ω = Y t ω} :=
    Filtration.IsComplete.measurableSet_of_ae_eq .univ (eventuallyEqSet_univ.2 hXY)
  refine (isLocalizingSequence_const_top 𝓕 P).locally_of_indicator (fun _ ↦ hG) monotone_const
    (hXY.mono fun ω hω ↦ .of_forall fun _ ↦ hω) fun _ ↦ ?_
  convert hY.indicator_of_bot hG using 2 with t
  rw [stopIndicator_const_top]
  exact indicator_congr fun ω hω ↦ hω t

/-- On a complete filtration, a process with values in a second-countable pseudometrizable space is
locally adapted if and only if it is adapted. -/
@[simp]
theorem locally_stronglyAdapted_iff [PseudoMetrizableSpace E] [SecondCountableTopology E]
    [𝓕.IsComplete P] :
    Locally (StronglyAdapted 𝓕) 𝓕 X P ↔ StronglyAdapted 𝓕 X := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ .of_prop hX⟩
  obtain ⟨Y, hY, hYX⟩ := hX.exists_stronglyAdapted_ae_eq fun _ h ↦ h
  exact (hY.aestronglyAdapted.congr (P := P) hYX).stronglyAdapted

end ProbabilityTheory
