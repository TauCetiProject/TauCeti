/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Predictable.StrictPast
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftStep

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
* `MeasureTheory.tendsto_stoppedValue_leftLimProcess`: along increasing times which announce `τ`,
  the values of a path converge to its left value at `τ`.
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

variable {Ω ι E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace E] {M M' : ι → Ω → E}
  {τ : Ω → WithTop ι}

/-- A process with càdlàg paths has a left-limit process `M'`: `M' s ω` is the limit of `M x ω`
along the times `x < s`, and `M'` is `M` at the initial time. -/
theorem exists_leftLimProcess_of_isCadlag [TopologicalSpace ι] [OrderTopology ι]
    (hM : ∀ ω, IsCadlag (M · ω)) :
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

/-- Along increasing times `σ n ≤ τ` which announce `τ`, the values of a path converge to its left
value at `τ`, where `τ` is finite. -/
theorem tendsto_stoppedValue_leftLimProcess {σ : ℕ → Ω → WithTop ι} {ω : Ω} (hmono : Monotone σ)
    (hle : ∀ n, σ n ≤ τ) (hlt : ∀ n ω, ⊥ < τ ω → σ n ω < τ ω)
    (hcof : ∀ ω (s : ι), s < τ ω → ∃ n, s ≤ σ n ω) (hbot : M' ⊥ ω = M ⊥ ω)
    (hM' : ∀ s, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω))) (hω : τ ω ≠ ⊤) :
    Tendsto (fun n ↦ stoppedValue M (σ n) ω) atTop (𝓝 (stoppedValue M' τ ω)) := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hω
  rw [stoppedValue_of_eq hs.symm]
  rcases eq_bot_or_bot_lt s with rfl | h0
  · have hσ (n : ℕ) : σ n ω = (⊥ : ι) := le_bot_iff.1 ((hle n ω).trans hs.symm.le)
    simp only [stoppedValue_of_eq (hσ _), hbot]
    exact tendsto_const_nhds
  · have hlt' (n : ℕ) : σ n ω < s := hs ▸ hlt n ω (hs ▸ WithTop.coe_lt_coe.2 h0)
    choose u hu using fun n ↦ WithTop.ne_top_iff_exists.1 (hlt' n).ne_top
    have hus (n : ℕ) : u n < s := WithTop.coe_lt_coe.1 (hu n ▸ hlt' n)
    have hlim : Tendsto (fun n ↦ (⟨u n, hus n⟩ : Iio s)) atTop atTop := by
      refine tendsto_atTop_atTop.2 fun x ↦ ?_
      obtain ⟨n, hn⟩ := hcof ω x (hs ▸ WithTop.coe_lt_coe.2 x.property)
      exact ⟨n, fun k hk ↦ Subtype.coe_le_coe.1
        (WithTop.coe_le_coe.1 (hu k ▸ hn.trans (hmono hk ω)))⟩
    simp only [stoppedValue_of_eq (hu _).symm]
    exact (hM' s).comp hlim

/-- The left value of a strongly adapted process `M` at a random time `τ`, on `{τ < ∞}`, is strongly
measurable for the strict past of `τ`. The time `τ` need not be a stopping time. The left values are
those of the paths of `M`, for every `ω`. -/
theorem StronglyAdapted.stronglyMeasurable_indicator_stoppedValue_leftLimProcess
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [PseudoMetrizableSpace E]
    [Zero E] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} (hM : StronglyAdapted 𝓕 M)
    (hbot : M' ⊥ = M ⊥) (hM' : ∀ ω s, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (τ : Ω → WithTop ι) :
    StronglyMeasurable[𝓕.leftMeasurableSpace τ]
      ({ω | τ ω < ⊤}.indicator (stoppedValue M' τ)) := by
  -- Approximate the left value by the values at the left steps of finite sets of times.
  obtain ⟨s, -, hs, hs'⟩ := TauCeti.exists_seq_finset_tendsto_leftStep ι
  simp only [lt_top_iff_ne_top]
  have hmeas (n : ℕ) := (hM.isStronglyPredictable_comp_leftStep
    (s n)).stronglyMeasurable_indicator_stoppedValue_left τ
  refine stronglyMeasurable_of_tendsto atTop hmeas (tendsto_pi_nhds.2 fun ω ↦ ?_)
  by_cases hω : τ ω = ⊤
  · simpa [hω] using tendsto_const_nhds
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
  simp only [indicator_of_mem (s := {ω | τ ω ≠ ⊤}) hω, stoppedValue_of_eq ht.symm]
  rcases eq_or_ne t ⊥ with rfl | h0
  · simpa [hbot] using tendsto_const_nhds
  have hstep : Tendsto (fun n ↦ (⟨(s n).leftStep t, Finset.leftStep_lt h0⟩ : Iio t)) atTop
      atTop := by
    refine tendsto_atTop.2 fun a ↦ ?_
    by_cases hcov : ∃ p, p ⋖ t
    · obtain ⟨p, hp⟩ := hcov
      filter_upwards [hs p t hp] with n hn
      exact Subtype.coe_le_coe.1 (hn ▸ hp.le_of_lt a.property)
    · filter_upwards [(hs' t h0 (not_exists.1 hcov)).eventually (Ioo_mem_nhdsLT a.property)]
        with n hn using Subtype.coe_le_coe.1 hn.1.le
  exact (hM' ω t).comp hstep

end MeasureTheory
