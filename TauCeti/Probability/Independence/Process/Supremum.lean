/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic

/-!
# Independence of the suprema of independent continuous processes

The supremum of a path over an uncountable time set is not a measurable function of the path for
the product σ-algebra. For almost surely continuous paths over a separable time set it agrees almost
surely with the supremum over a countable dense set of times, which is measurable. So independence
of the processes, as random paths, gives independence of their suprema.

## Main results

* `ProbabilityTheory.iIndepFun.iSup_of_ae_continuous`: the suprema of independent processes
  with almost surely continuous paths are independent.
-/

public section

open MeasureTheory TopologicalSpace

namespace ProbabilityTheory

/-- The suprema of independent processes with almost surely continuous paths over a separable
time space are independent. The supremum of a path that is not bounded above is `sSup ∅`,
so no boundedness is needed. -/
theorem iIndepFun.iSup_of_ae_continuous {Ω ι T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace T] [SeparableSpace T] {E : Type*} [ConditionallyCompleteLinearOrder E]
    [TopologicalSpace E] [OrderTopology E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : ι → T → Ω → E}
    (h : iIndepFun (fun i ω t ↦ X i t ω) P) (hX : ∀ i, ∀ᵐ ω ∂P, Continuous (X i · ω)) :
    iIndepFun (fun i ω ↦ ⨆ t, X i t ω) P := by
  obtain ⟨S, hSc, hS⟩ := exists_countable_dense T
  have := hSc.to_subtype
  refine (h.comp (fun _ f ↦ ⨆ s : S, f s) fun _ ↦ .iSup fun s ↦ measurable_pi_apply _).congr
    fun i ↦ ?_
  filter_upwards [hX i] with ω hω
  exact hS.ciSup' hω

end ProbabilityTheory
