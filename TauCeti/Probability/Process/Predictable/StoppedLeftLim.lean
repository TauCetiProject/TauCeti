/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Predictable.StrictPast
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Order.Cadlag

/-!
# The left-limit process at a random time

The left value of a path at a time `s` is its limit along the times `x < s`: the value at the
predecessor of `s` when there is one, and the left limit otherwise. At the initial time, which has
no earlier time, the left value is the value itself. The process `M'` of the left values of a
process `M`, its left-limit process, is given here by these two properties: `M' ⊥ = M ⊥`, and
`M x ω` tends to `M' s ω` along `atTop` on `Iio s`. The time index is a linear order with a least
element.

## Main statements

* `MeasureTheory.exists_leftLimProcess_of_isCadlag`: a process with càdlàg paths has a left-limit
  process.
* `MeasureTheory.StronglyAdapted.stronglyMeasurable_indicator_stoppedValue_leftLimProcess`: the left
  value of a strongly adapted process at any random time `τ`, on `{τ < ∞}`, is known strictly before
  `τ`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982,
  Sections 5.1–5.5.
-/

public section

open Filter Function Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {Ω ι E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [TopologicalSpace E] {M M' : ι → Ω → E}

/-- A process with càdlàg paths has a left-limit process `M'`: `M' s ω` is the limit of `M x ω`
along the times `x < s`, and `M'` is `M` at the initial time. -/
theorem exists_leftLimProcess_of_isCadlag (hM : ∀ ω, IsCadlag (M · ω)) :
    ∃ M' : ι → Ω → E, M' ⊥ = M ⊥ ∧
      ∀ ω s, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)) := by
  classical
  choose f hf _ using fun ω ↦ (hM ω).exists_forall_tendsto_coe_Iio_atTop
  refine ⟨update (fun s ω ↦ f ω s) ⊥ (M ⊥), update_self .., fun ω s ↦ ?_⟩
  rcases eq_or_ne s ⊥ with rfl | hs
  · -- There is no time before `⊥`.
    have : IsEmpty (Iio (⊥ : ι)) := ⟨fun x ↦ not_lt_bot x.property⟩
    simp only [filter_eq_bot_of_isEmpty, tendsto_bot]
  · simpa only [update_of_ne hs] using hf ω s

/-- The left value of a strongly adapted process `M` at a random time `τ`, on `{τ < ∞}`, is strongly
measurable for the strict past of `τ`. The time `τ` need not be a stopping time. The left values are
those of the paths of `M`, for every `ω`. -/
theorem StronglyAdapted.stronglyMeasurable_indicator_stoppedValue_leftLimProcess
    [SecondCountableTopology ι] [PseudoMetrizableSpace E] [Zero E] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ι mΩ} (hM : StronglyAdapted 𝓕 M) (hbot : M' ⊥ = M ⊥)
    (hM' : ∀ ω s, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) (τ : Ω → WithTop ι) :
    StronglyMeasurable[𝓕.leftMeasurableSpace τ]
      ({ω | τ ω < ⊤}.indicator (stoppedValue M' τ)) := by
  simp only [lt_top_iff_ne_top]
  exact (hM.isStronglyPredictable_of_tendsto_coe_Iio (hbot ▸ hM ⊥)
    fun ω t _ ↦ hM' ω t).stronglyMeasurable_indicator_stoppedValue_left τ

end MeasureTheory
