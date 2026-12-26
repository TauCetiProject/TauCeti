/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Stopping.Basic
import TauCeti.Probability.Martingale.RightLimit

/-!
# Martingales on the right-continuous hull of a filtration

A martingale with values in a Banach space whose paths are almost surely right-continuous at each
deterministic time remains a martingale after replacing its filtration by its right-continuous
hull. Neither completeness nor right continuity of the original filtration is required. The time set
is linearly ordered, each time has countably generated neighbourhoods from the right, and some times
may be isolated on the right. The exceptional null set for path
right continuity may depend on the time.

The same result holds for native local martingales with almost surely right-continuous paths
at each deterministic time, using exactly the original localizing sequence and its initial-time
indicators. It requires no literal adaptation or initial integrability of the original local
process.

These are lifting steps used when passing from a raw stochastic basis to its usual
augmentation. They do not adjoin null sets or complete the ambient measure.

The right limit of a martingale `M` along a sequence of times decreasing to `s` is almost surely the
conditional expectation of `M u`, for any later time `u > s`, given the right-continuous past of `s`
(`MeasureTheory.Martingale.ae_tendsto_condExp_rightCont`); right continuity of the paths at `s`
identifies it with the value `M s`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Chapter 1, §1.3 (Continuous-Time Martingales); see §1.2 (Stopping Times) for the
  right-continuous filtration hull.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory.Martingale

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [∀ s : ι, (𝓝[>] s).IsCountablyGenerated] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {ℱ : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {M : ι → Ω → E}

/-- A martingale with almost surely right-continuous paths at each fixed time remains a
martingale on the right-continuous hull of its filtration. No common exceptional null set,
completion, or right-continuity assumption on the filtration is needed, and times isolated on the
right are allowed. -/
theorem rightCont (hM : Martingale M ℱ μ)
    (hcont : ∀ s, ∀ᵐ ω ∂μ, ContinuousWithinAt (M · ω) (Ioi s) s) :
    Martingale M ℱ.rightCont μ := by
  refine ⟨fun t ↦ (hM.stronglyAdapted t).mono (ℱ.le_rightCont t), fun {s t} hst ↦ ?_⟩
  rcases eq_or_neBot (𝓝[>] s) with hs | hs
  · rw [ℱ.rightCont_eq_of_nhdsGT_eq_bot hs]
    exact hM.condExp_ae_eq hst
  rcases hst.eq_or_lt with rfl | hst
  · rw [condExp_of_stronglyMeasurable (ℱ.rightCont.le s)
      ((hM.stronglyAdapted s).mono (ℱ.le_rightCont s)) (hM.integrable s)]
  -- Along a sequence of times decreasing to `s`, the paths converge both to the conditional
  -- expectation and, by right continuity, to `M s`.
  obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[>] s)
  have hw' : Tendsto w atTop (𝓝[range w ∩ Ioi s] s) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhds_of_tendsto_nhdsWithin hw,
      (tendsto_nhdsWithin_iff.1 hw).2.mono fun n hn ↦ ⟨mem_range_self n, hn⟩⟩
  filter_upwards [hM.ae_tendsto_condExp_rightCont (countable_range w) hst, hcont s] with ω hω hcω
  exact tendsto_nhds_unique (hω.comp hw') (hcω.tendsto.comp hw)

end MeasureTheory.Martingale

namespace ProbabilityTheory.Locally

open MeasureTheory

/-- A native local martingale with almost surely right-continuous paths at each fixed time
remains local for the right-continuous hull, with its original raw localizing sequence.
No common exceptional null set, literal adaptation of the original process, or integrability
of its initial value is required. -/
theorem martingale_rightCont {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [∀ s : ι, (𝓝[>] s).IsCountablyGenerated]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ι mΩ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {M : ι → Ω → E}
    (hM : Locally (fun Y => Martingale Y ℱ μ) ℱ M μ)
    (hcont : ∀ s, ∀ᵐ ω ∂μ, ContinuousWithinAt (M · ω) (Ioi s) s) :
    Locally (fun Y => Martingale Y ℱ.rightCont μ) ℱ.rightCont M μ := by
  refine ⟨hM.localSeq, hM.isLocalizingSequence_localSeq.mono_filtration ℱ.le_rightCont,
    fun n => (hM.stoppedProcess_localSeq n).rightCont ?_⟩
  intro s
  filter_upwards [hcont s] with ω hω
  have hpath : ContinuousWithinAt
      (fun t => {ω | ⊥ < hM.localSeq n ω}.indicator (M t) ω) (Ioi s) s := by
    by_cases hω' : ⊥ < hM.localSeq n ω
    · simpa [hω'] using hω
    · simpa [hω'] using (continuousWithinAt_const (b := (0 : E)))
  exact hpath.stoppedProcess

end ProbabilityTheory.Locally
