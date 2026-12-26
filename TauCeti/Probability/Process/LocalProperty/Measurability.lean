/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.StopIndicator
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Probability.Process.AEStronglyAdapted
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Patching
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

Conversely, a process which is locally strongly predictable is indistinguishable from a strongly
predictable process. The process itself need not be predictable, even on a complete filtration,
since its paths are arbitrary on a null set, where they may be nonmeasurable functions of time.
Adaptedness only involves one time at once, so on a complete filtration a locally adapted process is
adapted.

On a complete filtration, an adapted or predictable process may be modified on a null event known at
the initial time. This turns a property of almost every path, such as being càdlàg or nondecreasing,
into a property of every path.

## Main statements

* `MeasureTheory.IsStronglyPredictable.stopIndicator`,
  `MeasureTheory.Filtration.isStable_isStronglyPredictable`: the strongly predictable processes form
  a stable class.
* `ProbabilityTheory.Locally.exists_isStronglyPredictable_indist`: a locally strongly predictable
  process is indistinguishable from a strongly predictable process.
* `ProbabilityTheory.locally_isStronglyPredictable_iff`: on a complete filtration, this
  characterizes the locally strongly predictable processes.
* `ProbabilityTheory.locally_stronglyAdapted_iff`: on a complete filtration, a process is locally
  adapted if and only if it is adapted.
* `MeasureTheory.StronglyAdapted.exists_indist_forall_of_ae` and
  `MeasureTheory.IsStronglyPredictable.exists_indist_forall_of_ae`: on a complete filtration, an
  adapted (predictable) process whose paths almost surely have a property which holds for the zero
  path is indistinguishable from an adapted (predictable) process all of whose paths have it.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapters III and VII.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §§1d and 2a.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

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

/-! ### Modification on a null event -/

section NullEvent

variable [Preorder ι] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] {p : (ι → E) → Prop}

/-- On a complete filtration, an adapted process whose paths almost surely have a property `p` which
holds for the zero path, such as being càdlàg or nondecreasing, is indistinguishable from an adapted
process all of whose paths have the property `p`. -/
theorem StronglyAdapted.exists_indist_forall_of_ae (hX : StronglyAdapted 𝓕 X) (hp : p fun _ ↦ 0)
    (h : ∀ᵐ ω ∂P, p (X · ω)) :
    ∃ Y : ι → Ω → E, StronglyAdapted 𝓕 Y ∧ (∀ ω, p (Y · ω)) ∧ X ≡ᵐ[P] Y := by
  have hG (t : ι) : MeasurableSet[𝓕 t] {ω | p (X · ω)} :=
    Filtration.IsComplete.measurableSet_of_ae_eq .univ (eventuallyEqSet_univ.2 h)
  refine ⟨fun t ↦ {ω | p (X · ω)}.indicator (X t), fun t ↦ (hX t).indicator (hG t),
    fun ω ↦ ?_, ?_⟩
  · by_cases hω : p (X · ω) <;> simp [hω, hp]
  · filter_upwards [h] with ω hω t
    simp [hω]

/-- On a complete filtration, a predictable process whose paths almost surely have a property `p`
which holds for the zero path, such as being càdlàg or nondecreasing, is indistinguishable from a
predictable process all of whose paths have the property `p`. -/
theorem IsStronglyPredictable.exists_indist_forall_of_ae {ι : Type*} [PartialOrder ι] [OrderBot ι]
    {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] {p : (ι → E) → Prop} {X : ι → Ω → E}
    (hX : IsStronglyPredictable 𝓕 X) (hp : p fun _ ↦ 0) (h : ∀ᵐ ω ∂P, p (X · ω)) :
    ∃ Y : ι → Ω → E, IsStronglyPredictable 𝓕 Y ∧ (∀ ω, p (Y · ω)) ∧ X ≡ᵐ[P] Y := by
  have hG : MeasurableSet[𝓕 ⊥] {ω | p (X · ω)} :=
    Filtration.IsComplete.measurableSet_of_ae_eq .univ (eventuallyEqSet_univ.2 h)
  refine ⟨fun t ↦ {ω | p (X · ω)}.indicator (X t), hX.indicator_of_bot hG, fun ω ↦ ?_, ?_⟩
  · by_cases hω : p (X · ω) <;> simp [hω, hp]
  · filter_upwards [h] with ω hω t
    simp [hω]

end NullEvent

end MeasureTheory

/-! ### Locally predictable and locally adapted processes -/

namespace ProbabilityTheory

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {𝓕 : Filtration ι mΩ}

/-- A process which is locally strongly predictable is indistinguishable from a strongly predictable
process. The filtration need not be complete. -/
theorem Locally.exists_isStronglyPredictable_indist [IsCompletelyMetrizableSpace E]
    (hX : Locally (IsStronglyPredictable 𝓕) 𝓕 X P) :
    ∃ Y : ι → Ω → E, IsStronglyPredictable 𝓕 Y ∧ X ≡ᵐ[P] Y := by
  classical
  let Z (n : ℕ) (q : ι × Ω) : E := stopIndicator (hX.localSeq n) X q.1 q.2
  have hZ (n : ℕ) : StronglyMeasurable[𝓕.predictable] (Z n) := hX.stopIndicator_localSeq n
  -- The limit of the stopped processes, where it exists, is predictable.
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  refine ⟨fun t ω ↦ if ∃ c, Tendsto (Z · (t, ω)) atTop (𝓝 c) then limUnder atTop (Z · (t, ω))
    else 0, (StronglyMeasurable.limUnder hZ).ite
      (StronglyMeasurable.measurableSet_exists_tendsto hZ) stronglyMeasurable_const, ?_⟩
  filter_upwards [hX.isLocalizingSequence_localSeq.toIsPreLocalizingSequence
    |>.ae_eventually_eqOn_stopIndicator (X := X)] with ω hω t
  have hlim : Tendsto (Z · (t, ω)) atTop (𝓝 (X t ω)) :=
    tendsto_const_nhds.congr' ((hω t).mono fun n hn ↦ (hn self_mem_Iic).symm)
  rw [ite_eq_left ⟨_, hlim⟩, hlim.limUnder_eq]

/-- On a complete filtration, a process is locally strongly predictable if and only if it is
indistinguishable from a strongly predictable process. -/
theorem locally_isStronglyPredictable_iff [PseudoMetrizableSpace E] [𝓕.IsComplete P] :
    Locally (IsStronglyPredictable 𝓕) 𝓕 X P ↔
      ∃ Y : ι → Ω → E, IsStronglyPredictable 𝓕 Y ∧ X ≡ᵐ[P] Y := by
  constructor
  · intro hX
    obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
    obtain ⟨Y, hY, -, hYX⟩ := TauCeti.exists_isStronglyPredictable_patch_stopIndicator
      hτ.tendsto_top h fun n m hnm ↦ by
        filter_upwards [hτ.mono] with ω hω t using
          stopIndicator_stopIndicator_apply_of_le (hω hnm) X t
    exact ⟨Y, hY, TauCeti.indist_of_stopIndicator hτ.tendsto_top fun n ↦ (hYX n).symm⟩
  · rintro ⟨Y, hY, hXY⟩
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
theorem locally_stronglyAdapted_iff [PseudoMetrizableSpace E] [SecondCountableTopology E]
    [𝓕.IsComplete P] :
    Locally (StronglyAdapted 𝓕) 𝓕 X P ↔ StronglyAdapted 𝓕 X := by
  refine ⟨fun hX ↦ TauCeti.AEStronglyAdapted.stronglyAdapted (P := P) ?_, fun hX ↦ .of_prop hX⟩
  -- On an event `G` of full measure, `X t` is the limit of the values of the stopped processes.
  let G : Set Ω := {ω | ∀ t, ∀ᶠ n in atTop, stopIndicator (hX.localSeq n) X t ω = X t ω}
  have hG : ∀ᵐ ω ∂P, ω ∈ G :=
    hX.isLocalizingSequence_localSeq.toIsPreLocalizingSequence.ae_eventually_eqOn_stopIndicator
      |>.mono fun ω hω t ↦ (hω t).mono fun n hn ↦ hn self_mem_Iic
  have hG_meas (t : ι) : MeasurableSet[𝓕 t] G :=
    Filtration.IsComplete.measurableSet_of_ae_eq .univ (eventuallyEqSet_univ.2 hG)
  refine TauCeti.aestronglyAdapted_def.2 ⟨fun t ↦ G.indicator (X t), fun t ↦
    stronglyMeasurable_of_tendsto atTop
      (fun n ↦ (hX.stopIndicator_localSeq n t).indicator (hG_meas t))
      (tendsto_pi_nhds.2 fun ω ↦ ?_),
    hG.mono fun ω hω t ↦ (indicator_of_mem hω _).symm⟩
  refine tendsto_const_nhds.congr' ?_
  by_cases hω : ω ∈ G
  · filter_upwards [hω t] with n hn
    simp [hω, hn]
  · simp [hω]

end ProbabilityTheory
