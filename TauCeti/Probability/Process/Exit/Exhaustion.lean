/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.WithTop
import TauCeti.Probability.Process.HittingTime

/-!
# Exhaustion of first exits from expanding open domains

If a continuous path is covered by an increasing sequence of open sets on a compact time interval,
then it stays in one of them on this interval. Consequently its first exit times from the sets, the
native `Function.hittingAfter` times for the complements, converge to its first exit time from their
union (`Continuous.tendsto_hittingAfter_compl_iUnion`). If the sets cover the whole path, the exit
times tend to infinity (`Continuous.tendsto_hittingAfter_compl`). This is the pathwise exhaustion
step in localization arguments; it asserts neither measurability nor a stopping-time property of the
exits.

The proof uses `IsCompact.elim_directed_cover`, applied to the image of a compact time interval.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Continuous

variable {E Ω : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E} {ω : Ω}

/-- If an increasing sequence of open sets covers a continuous path up to the time `T`, then the
first exit times of the path from these sets eventually lie strictly beyond `T`. -/
theorem eventually_lt_hittingAfter_compl (hX : Continuous (X · ω))
    {U : ℕ → Set E} (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U) {T : ℝ≥0}
    (hcover : ∀ t ≤ T, ∃ n, X t ω ∈ U n) :
    ∀ᶠ n in atTop, (T : WithTop ℝ≥0) < Function.hittingAfter (X · ω) (U n)ᶜ 0 := by
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := T).image hX).elim_directed_cover U hU
    (by rintro _ ⟨t, ht, rfl⟩; exact mem_iUnion.mpr (hcover t ht.2)) hmono.directed_le
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← not_le, (hU n).isClosed_compl.hittingAfter_le_iff_of_isRightContinuous hX.isRightContinuous]
  rintro ⟨t, ht, hnot⟩
  exact hnot (hmono hn (hN ⟨t, ht, rfl⟩))

/-- The first exit times of a continuous path from an increasing sequence of open sets converge to
its first exit time from their union, which may be infinite. -/
theorem tendsto_hittingAfter_compl_iUnion (hX : Continuous (X · ω))
    {U : ℕ → Set E} (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U) :
    Tendsto (fun n ↦ Function.hittingAfter (X · ω) (U n)ᶜ 0) atTop
      (𝓝 (Function.hittingAfter (X · ω) (⋃ n, U n)ᶜ 0)) := by
  refine tendsto_order.2 ⟨fun s hs ↦ ?_, fun s hs ↦ .of_forall fun n ↦ ?_⟩
  · lift s to ℝ≥0 using hs.ne_top
    refine hX.eventually_lt_hittingAfter_compl hU hmono fun t ht ↦ mem_iUnion.1 ?_
    exact notMem_compl_iff.1 (Function.notMem_of_lt_hittingAfter (f := (X · ω)) zero_le
      ((WithTop.coe_le_coe.2 ht).trans_lt hs))
  · exact (Function.hittingAfter_set_antitone (X · ω) 0
      (compl_subset_compl.2 (subset_iUnion U n))).trans_lt hs

/-- First exits of a continuous path from an increasing open cover tend to infinity. The sets need
only cover this path, not the entire state space. No probabilistic or filtration assumptions are
needed. -/
theorem tendsto_hittingAfter_compl (hX : Continuous (X · ω))
    {U : ℕ → Set E} (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U)
    (hcover : ∀ t, ∃ n, X t ω ∈ U n) :
    Tendsto (fun n ↦ Function.hittingAfter (X · ω) (U n)ᶜ 0) atTop (𝓝 ⊤) := by
  have h := hX.tendsto_hittingAfter_compl_iUnion hU hmono
  rwa [Function.hittingAfter_eq_top_iff.2 fun t _ ↦ notMem_compl_iff.2
    (mem_iUnion.2 (hcover t))] at h

end Continuous
