/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.HittingTime.InverseClock
import TauCeti.Probability.Process.HittingTime.Sampled

/-!
# The passage of a process between two levels before another process exceeds a level

Let `X` and `Y` be adapted processes with almost surely continuous paths, indexed by a densely
ordered, conditionally complete and second-countable time axis with a least element, and let `X`
start at most at `k ≤ k'`. The passage of `X` from `k` to `k'` takes place between the first times
at which `X` exceeds `k` and `k'`. This file cuts off both times at a horizon `T` and at the first
time at which `Y` exceeds a level `c`. If `X` exceeds `k'` and `Y` stays at most `c` up to time `T`,
then `X` has the values `k` and `k'` at these times. If `X` stays at most `k` up to time `T`, they
agree.

Good-`λ` inequalities compare the maximal functions of two processes by estimating the increment of
a process between these two times.

As the paths are continuous only almost surely and the filtration is arbitrary, the first times
themselves need not be stopping times. They agree almost surely with stopping times for the
right-continuous hull of the filtration.

## Main results

* `MeasureTheory.Adapted.exists_isStoppingTime_rightCont_stoppedValue_eq`: the two stopping times.

## References

* D. L. Burkholder and R. F. Gundy, *Extrapolation and interpolation of quasi-linear operators on
  martingales*, Acta Math. 124 (1970), 249–304.
-/

public section

open Set

namespace MeasureTheory

variable {ι Ω α β : Type*} [ConditionallyCompleteLinearOrderBot ι] [DenselyOrdered ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
  [MeasurableSpace β] [OpensMeasurableSpace β]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {X : ι → Ω → α} {Y : ι → Ω → β}

/-- **The passage of `X` from `k` to `k'` before `Y` exceeds `c`.** Let the time axis be densely
ordered, conditionally complete and second-countable, with a least element. Let `X` and `Y` be
adapted with almost surely continuous paths, and let `X` start at most at `k ≤ k'`. There are
stopping times `σ ≤ τ ≤ T` for the right-continuous hull of the filtration such that almost surely

* the two times agree, or `Y` is at most `c` at time `τ`;
* the two times agree if `X` stays at most `k` up to time `T`;
* `X` has the values `k` and `k'` at them if `X` exceeds `k'` and `Y` stays at most `c` up to time
  `T`. -/
theorem Adapted.exists_isStoppingTime_rightCont_stoppedValue_eq (hX : Adapted 𝓕 X)
    (hY : Adapted 𝓕 Y) (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hYc : ∀ᵐ ω ∂P, Continuous (Y · ω))
    {k k' : α} (hk : k ≤ k') (c : β) (hX0 : ∀ᵐ ω ∂P, X ⊥ ω ≤ k) (T : ι) :
    ∃ σ τ : Ω → WithTop ι, IsStoppingTime 𝓕.rightCont σ ∧ IsStoppingTime 𝓕.rightCont τ ∧
      σ ≤ τ ∧ (∀ ω, τ ω ≤ T) ∧
      ∀ᵐ ω ∂P, (σ ω = τ ω ∨ stoppedValue Y τ ω ≤ c) ∧ ((∀ s ≤ T, X s ω ≤ k) → σ ω = τ ω) ∧
        ((∃ s ≤ T, k' < X s ω) → (∀ s ≤ T, Y s ω ≤ c) →
          stoppedValue X σ ω = k ∧ stoppedValue X τ ω = k') := by
  have hXr (l : α) : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω ∈ Ioi l :=
    hXc.mono fun _ h ↦ (continuous_Prop.2 (isOpen_Ioi.preimage h)).isRightContinuous
  obtain ⟨a, ha, hae⟩ :=
    hX.exists_isStoppingTime_rightCont_ae_eq_hittingAfter measurableSet_Ioi (hXr k) ⊥
  obtain ⟨a', ha', hae'⟩ :=
    hX.exists_isStoppingTime_rightCont_ae_eq_hittingAfter measurableSet_Ioi (hXr k') ⊥
  obtain ⟨b, hb, hbe⟩ := hY.exists_isStoppingTime_rightCont_ae_eq_hittingAfter
    (measurableSet_Ioi (a := c))
    (hYc.mono fun _ h ↦ (continuous_Prop.2 (isOpen_Ioi.preimage h)).isRightContinuous) ⊥
  -- the first passages of `X` above `k` and `k'`, cut off at that of `Y` above `c` and at `T`
  have hT := isStoppingTime_const 𝓕.rightCont T
  refine ⟨fun ω ↦ min (min T (min (a ω) (a' ω))) (min T (b ω)),
    fun ω ↦ min (min T (a' ω)) (min T (b ω)),
    (hT.min (ha.min ha')).min (hT.min hb), (hT.min ha').min (hT.min hb),
    fun ω ↦ min_le_min_right _ (min_le_min_left _ (min_le_right _ _)),
    fun ω ↦ (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  filter_upwards [hXc, hYc, hX0, hae, hae', hbe] with ω h1 h2 h3 h4 h5 h6
  have hkk : a ω ≤ a' ω := by
    rw [h4, h5]
    exact Function.hittingAfter_set_antitone _ _ (Ioi_subset_Ioi hk)
  simp only [stoppedValue, min_eq_left hkk]
  simp only [h4, h5, h6]
  refine ⟨?_, fun hXle ↦ ?_, fun ⟨s, hs, hsk⟩ hYle ↦ ?_⟩
  · rcases le_or_gt (Y ⊥ ω) c with h | h
    · refine .inr (h2.isLeftContinuous.apply_le_of_le_hittingAfter_Ioi h bot_le ?_)
      rw [WithTop.untopA_eq_untop (ne_top_of_le_ne_top WithTop.coe_ne_top
        ((min_le_left _ _).trans (min_le_left _ _))), WithTop.coe_untop]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · -- if `Y` starts above `c`, both times are the initial time
      have h0 : min (T : WithTop ι) (Function.hittingAfter (Y · ω) (Ioi c) ⊥) = ⊥ := le_bot_iff.1
        ((min_le_right _ _).trans (Function.hittingAfter_le_of_mem (f := (Y · ω)) le_rfl h))
      exact .inl (by rw [h0, min_bot_right, min_bot_right])
  · rw [Function.min_hittingAfter_eq_left (f := (X · ω)) (A := Ioi k) fun s hs ↦
        (hXle s hs.2).not_gt,
      Function.min_hittingAfter_eq_left (f := (X · ω)) (A := Ioi k') fun s hs ↦
        ((hXle s hs.2).trans hk).not_gt]
  · rw [Function.min_hittingAfter_eq_left (f := (Y · ω)) (A := Ioi c) fun s hs ↦
        (hYle s hs.2).not_gt, min_eq_left (min_le_left _ _), min_eq_left (min_le_left _ _)]
    exact ⟨h1.apply_untopA_min_hittingAfter_Ioi_eq h3 ⟨s, ⟨bot_le, hs⟩, hk.trans_lt hsk⟩,
      h1.apply_untopA_min_hittingAfter_Ioi_eq (h3.trans hk) ⟨s, ⟨bot_le, hs⟩, hsk⟩⟩

end MeasureTheory
