/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Independent increments of partial sums

Summing independent random variables over an increasing family of finite sets gives a
process with independent increments. The sets may stay constant over some time intervals,
as happens when observing a random walk on a finite time grid.
-/

public section

open MeasureTheory TauCeti.Probability

namespace ProbabilityTheory

/-- Partial sums of an independent family over increasing finite sets have independent
increments. -/
theorem iIndepFun.hasIndepIncrements_finsetSum {ι T Ω E : Type*} [Preorder T]
    [MeasurableSpace Ω] [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
    {P : Measure Ω} {X : ι → Ω → E} (hX : iIndepFun X P)
    (hm : ∀ i, AEMeasurable (X i) P)
    {S : T → Finset ι} (hS : Monotone S) :
    HasIndepIncrements (fun t ω ↦ ∑ i ∈ S t, X i ω) P := by
  classical
  intro n t ht
  let B (i : Fin n) := S (t i.succ) \ S (t i.castSucc)
  have hd : Pairwise (Function.onFun Disjoint fun i ↦ (B i : Set ι)) := by
    apply Pairwise.of_lt
    intro i j hij
    exact Finset.disjoint_coe.mpr <| Finset.disjoint_sdiff.mono_left
      (Finset.sdiff_subset.trans (hS (ht (Fin.succ_le_castSucc_iff.mpr hij))))
  simp_rw [← Finset.sum_sdiff_eq_sub (hS (ht (Fin.castSucc_le_succ _)))]
  let Y (i) := (hm i).mk (X i)
  have hY : iIndepFun Y P := hX.congr fun i ↦ (hm i).ae_eq_mk
  have hblock := hY.iIndep_blockSigma (fun _ i _ ↦ (hm i).measurable_mk) hd
  have hi : iIndepFun (fun i ω ↦ ∑ k ∈ B i, Y k ω) P := by
    refine iIndep_of_iIndep_of_le hblock fun i ↦ Measurable.comap_le ?_
    exact Finset.measurable_sum _ fun _ hk ↦ measurable_blockSigma_of_mem hk
  refine hi.congr fun i ↦ ?_
  simpa only [← Finset.sum_apply] using
    (eventuallyEq_sum (s := B i) fun k _ ↦ (hm k).ae_eq_mk.symm)

end ProbabilityTheory
