/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Time
public import TauCeti.Probability.Process.SectionTheorem.Basic

/-!
# The predictable section theorem

Let `A ⊆ ι × Ω` be a predictable set of a filtration on a space `Ω` with a finite measure, and let
`ε > 0`. The predictable section theorem gives a predictable time `τ` whose graph is contained in
`A` and which is finite on the projection of `A` on `Ω`, except on a set of measure at most `ε`. It
is the case of the predictable times in the abstract section theorem
`MeasureTheory.IsSectionClass.exists_section`.

Consequently, for an s-finite measure, a predictable set which meets the graph of every predictable
time in an evanescent set is evanescent, and two strongly predictable processes with values in a
metrizable space which agree almost surely at every predictable time are indistinguishable.
Agreement at all stopping times, which is needed for optional processes, is not required here.

The time set is any conditionally complete linear order with a least element whose order topology is
second countable, such as `ℕ`, `[0, ∞)` or a compact interval. The filtration is arbitrary: neither
right continuity nor completeness is assumed.

## Main results

* `MeasureTheory.Filtration.isSectionClass_isPredictableTime`: the predictable times of a filtration
  form a section class.
* `MeasureTheory.Measure.exists_isPredictableTime_section`: the predictable section theorem, for a
  finite measure.
* `MeasurableSet.measure_snd_image_eq_zero_of_isPredictableTime`: for an s-finite measure, a
  predictable set whose intersection with the graph of every predictable time is evanescent is
  evanescent.
* `MeasureTheory.IsStronglyPredictable.indist_of_forall_isPredictableTime`: for an s-finite measure,
  two strongly predictable processes with values in a metrizable space which agree almost surely at
  every predictable time are indistinguishable.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Theorems 4.5–4.8.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, Chapter IV, Theorems 85 and 86.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, Section 6.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/SectionTheorem.lean` by Rémy Degenne, declarations
`isSectionClass_isPredictableTime`, `exists_isPredictableTime_section`,
`measure_snd_image_eq_zero_of_isPredictableTime` and
`IsStronglyPredictable.indistinguishable_of_stoppedValue`.
-/

public section

open ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω}

/-- The predictable times of a filtration form a class of random times to which the abstract section
theorem applies. -/
theorem Filtration.isSectionClass_isPredictableTime (𝓕 : Filtration ι mΩ) :
    IsSectionClass {τ : Ω → WithTop ι | IsPredictableTime 𝓕 τ} where
  measurable _ hτ := hτ.isStoppingTime.measurable'
  bot_mem := .bot 𝓕
  min_mem _ hσ _ hτ := hσ.min hτ
  ite_lt_mem _ hσ _ hτ := hσ.restrict_lt hτ
  iSup_mem _ hτ := .iSup hτ
  piecewise_top_mem τ hτ B hB := by
    classical
    rw [← 𝓕.predictable_eq_generateFrom_stochIco] at hB
    exact hτ.piecewise_top (𝓕.measurableSet_leftMeasurableSpace_snd_image_stochGraph_inter hB)

variable {𝓕 : Filtration ι mΩ}

/-- **Predictable section theorem.** Let `P` be a finite measure, `A` a predictable set and `ε > 0`.
There is a predictable time `τ` whose graph is contained in `A` and which is finite on the
projection of `A` on `Ω`, except on a set of measure at most `ε`. -/
theorem Measure.exists_isPredictableTime_section (P : Measure Ω) [IsFiniteMeasure P]
    {A : Set (ι × Ω)} (hA : MeasurableSet[𝓕.predictable] A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ τ, IsPredictableTime 𝓕 τ ∧ stochGraph τ ⊆ A ∧ P (Prod.snd '' A) ≤ P {ω | τ ω ≠ ⊤} + ε := by
  rw [𝓕.predictable_eq_generateFrom_stochIco] at hA
  exact 𝓕.isSectionClass_isPredictableTime.exists_section P hA hε

variable {P : Measure Ω} [SFinite P]

/-- If a predictable set `A` meets the graph of every predictable time in an evanescent set, then
`A` is evanescent: its projection on `Ω` is a null set. The measure is only assumed to be
s-finite. -/
theorem _root_.MeasurableSet.measure_snd_image_eq_zero_of_isPredictableTime {A : Set (ι × Ω)}
    (hA : MeasurableSet[𝓕.predictable] A)
    (h : ∀ τ, IsPredictableTime 𝓕 τ → P (Prod.snd '' (stochGraph τ ∩ A)) = 0) :
    P (Prod.snd '' A) = 0 := by
  rw [𝓕.predictable_eq_generateFrom_stochIco] at hA
  exact 𝓕.isSectionClass_isPredictableTime.measure_snd_image_eq_zero hA h

/-- Two strongly predictable processes with values in a metrizable space which agree almost surely,
for an s-finite measure, at every predictable time, on the event that it is finite, are
indistinguishable. -/
theorem IsStronglyPredictable.indist_of_forall_isPredictableTime {E : Type*} [TopologicalSpace E]
    [MetrizableSpace E] {X Y : ι → Ω → E} (hX : IsStronglyPredictable 𝓕 X)
    (hY : IsStronglyPredictable 𝓕 Y)
    (h : ∀ τ, IsPredictableTime 𝓕 τ →
      ∀ᵐ ω ∂P, τ ω ≠ ⊤ → stoppedValue X τ ω = stoppedValue Y τ ω) :
    X ≡ᵐ[P] Y := by
  rw [IsStronglyPredictable, 𝓕.predictable_eq_generateFrom_stochIco] at hX hY
  exact 𝓕.isSectionClass_isPredictableTime.indist_of_stoppedValue hX hY h

end MeasureTheory
