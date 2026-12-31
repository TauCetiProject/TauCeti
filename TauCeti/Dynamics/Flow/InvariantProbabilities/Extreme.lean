/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.InvariantProbabilities.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.Algebra.Group.Action.TypeTags
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Extreme invariant probabilities of continuous flows

A probability invariant under a continuous flow is extreme among invariant probabilities
exactly when its additive action is ergodic. The action characterization uses measurable
sets that are invariant almost everywhere under each time map.

A flow-invariant probability that is absolutely continuous with respect to a flow-ergodic
probability equals it (`Flow.eq_of_absolutelyContinuous`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Flow

variable {τ X : Type*} [TopologicalSpace τ] [AddMonoid τ] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] (ϕ : Flow τ X)

private theorem image_flowInvariantProbabilities_eq_invariantMeasuresOfMeasureUnivEq :
    let : AddAction τ X := ϕ.toAddAction
    ((↑) : ProbabilityMeasure X → Measure X) '' flowInvariantProbabilities ϕ =
      TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq (Multiplicative τ) X 1 := by
  let : AddAction τ X := ϕ.toAddAction
  let : MeasurableConstSMul (Multiplicative τ) X :=
    ⟨fun t ↦ (ϕ.continuous_toFun t.toAdd).measurable⟩
  ext μ
  constructor
  · rintro ⟨ν, hν, rfl⟩
    exact TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.2
      ⟨⟨fun t _ hs ↦
        (mem_flowInvariantProbabilities.1 hν t.toAdd).measure_preimage hs.nullMeasurableSet⟩,
        measure_univ⟩
  · intro h
    obtain ⟨hμ, hmass⟩ := TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.1 h
    have : SMulInvariantMeasure (Multiplicative τ) X μ := hμ
    exact ⟨⟨μ, ⟨hmass⟩⟩, mem_flowInvariantProbabilities.2 fun t ↦
      measurePreserving_smul (Multiplicative.ofAdd t) μ, rfl⟩

/-- A probability measure is extreme among the flow-invariant probabilities if and only if it is
ergodic for the flow action. -/
theorem mem_extremePoints_flowInvariantProbabilities_iff (ν : ProbabilityMeasure X) :
    (ν : Measure X) ∈ extremePoints ℝ≥0∞
      (((↑) : ProbabilityMeasure X → Measure X) '' flowInvariantProbabilities ϕ) ↔
      @ErgodicVAdd τ X ϕ.toAddAction.toVAdd _ (ν : Measure X) := by
  let : AddAction τ X := ϕ.toAddAction
  let : MeasurableConstSMul (Multiplicative τ) X :=
    ⟨fun t ↦ (ϕ.continuous_toFun t.toAdd).measurable⟩
  rw [image_flowInvariantProbabilities_eq_invariantMeasuresOfMeasureUnivEq,
    ← ErgodicSMul.iff_mem_extremePoints]
  constructor
  · intro h
    let : VAddInvariantMeasure τ X (ν : Measure X) :=
      ⟨fun t _ hs ↦ h.measure_preimage_smul (Multiplicative.ofAdd t) hs⟩
    exact ⟨fun hs ht ↦ h.aeconst_of_forall_preimage_smul_ae_eq hs fun t ↦ ht t.toAdd⟩
  · intro h
    let : SMulInvariantMeasure (Multiplicative τ) X (ν : Measure X) :=
      ⟨fun t _ hs ↦ h.measure_preimage_vadd t.toAdd hs⟩
    exact ⟨fun hs ht ↦ h.aeconst_of_forall_preimage_vadd_ae_eq hs
      fun t ↦ ht (Multiplicative.ofAdd t)⟩

/-- The extreme points of the flow-invariant probabilities, viewed as measures, are exactly the
ergodic probabilities. -/
theorem extremePoints_flowInvariantProbabilities :
    extremePoints ℝ≥0∞ (((↑) : ProbabilityMeasure X → Measure X) '' flowInvariantProbabilities ϕ) =
      ((↑) : ProbabilityMeasure X → Measure X) ''
        {ν | @ErgodicVAdd τ X ϕ.toAddAction.toVAdd _ (ν : Measure X)} := by
  ext μ
  constructor
  · intro h
    obtain ⟨ν, _, rfl⟩ := extremePoints_subset h
    exact ⟨ν, (mem_extremePoints_flowInvariantProbabilities_iff ϕ ν).1 h, rfl⟩
  · rintro ⟨ν, h, rfl⟩
    exact (mem_extremePoints_flowInvariantProbabilities_iff ϕ ν).2 h

omit [BorelSpace X] in
/-- A flow-invariant probability measure absolutely continuous with respect to a flow-ergodic
probability measure equals it. -/
theorem eq_of_absolutelyContinuous {μ ν : ProbabilityMeasure X}
    (hμ : @ErgodicVAdd τ X ϕ.toAddAction.toVAdd _ (μ : Measure X))
    (hν : ν ∈ flowInvariantProbabilities ϕ) (hνμ : (ν : Measure X) ≪ (μ : Measure X)) :
    ν = μ := by
  let : AddAction τ X := ϕ.toAddAction
  let : MeasurableConstVAdd τ X := ⟨fun t ↦ (mem_flowInvariantProbabilities.1 hν t).measurable⟩
  let : VAddInvariantMeasure τ X (ν : Measure X) :=
    ⟨fun t _ hs ↦ (mem_flowInvariantProbabilities.1 hν t).measure_preimage hs.nullMeasurableSet⟩
  have : ErgodicSMul (Multiplicative τ) X (μ : Measure X) :=
    TauCeti.ergodicVAdd_iff_ergodicSMul_multiplicative.1 hμ
  exact ProbabilityMeasure.toMeasure_injective
    (ErgodicSMul.eq_of_absolutelyContinuous (Multiplicative τ) hνμ)

end Flow
