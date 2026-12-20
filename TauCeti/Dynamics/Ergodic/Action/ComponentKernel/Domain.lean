/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.NormalizerReturns
import TauCeti.MeasureTheory.Function.Lusin
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Compact sets of regular components

On a large compact set the equivalence relation of having the same
component probability is closed. This permits passage to limits for
pairs of points on different orbits.
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [StandardBorelSpace X]

/-- On this set the component law is invariant, transforms exactly under
the normalizer, and has a closed equality relation. -/
structure ComponentDomain (U : Subgroup G) (μ : Measure X) [IsFiniteMeasure μ]
    (C : Set X) : Prop where
  compact : IsCompact C
  invariant : ∀ x ∈ C, SMulInvariantMeasure U X (actionComponentKernel U μ x)
  covariant : ∀ x ∈ C, ∀ g ∈ Subgroup.normalizer (U : Set G),
    g • x ∈ C → (actionComponentKernel U μ x).map (g • ·) = actionComponentKernel U μ (g • x)
  closed : IsClosed {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧
    actionComponentKernel U μ p.1 = actionComponentKernel U μ p.2}

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [BorelSpace X] [ContinuousSMul G X] [HasOuterApproxClosed X]
  {U : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]

/-- The compact domain may have arbitrarily small complement. -/
theorem exists_componentDomain (hU : IsClosed (U : Set G)) (μ : Measure X)
    [IsFiniteMeasure μ] [SMulInvariantMeasure U X μ] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set X, ComponentDomain U μ C ∧ μ Cᶜ < ε := by
  obtain ⟨Q, hQ, he⟩ := exists_conull_normalizer_covariant hU μ
  have : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hi := ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := U) (μ := μ)
  let F : X → MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ≥0∞ :=
    fun x A ↦ actionComponentKernel U μ x A.val
  have hF : Measurable F := Measurable.of_eval fun A ↦
    ((actionComponentKernel U μ).measurable_coe
      (MeasureTheory.measurableSet_probabilityMeasureCodeIndex A)).mono aeSMulInvariants_le le_rfl
  obtain ⟨C, hc, hC, hm, hcont⟩ := hF.aemeasurable.exists_isCompact_measure_compl_lt_continuousOn
    (A := {x | x ∈ Q ∧ ErgodicSMul U X (actionComponentKernel U μ x)}) (hQ.and hi) hε
  refine ⟨C, ⟨hC, fun x hx ↦ (hc hx).2.toSMulInvariantMeasure,
    fun x hx k hk hy ↦ he x (hc hx).1 k hk (hc hy).1, ?_⟩, hm⟩
  have h1 : ContinuousOn (F ∘ Prod.fst) (C ×ˢ C) := hcont.comp continuousOn_fst
    fun _ hp ↦ hp.1
  have h2 : ContinuousOn (F ∘ Prod.snd) (C ×ˢ C) := hcont.comp continuousOn_snd
    fun _ hp ↦ hp.2
  have h := (h1.prodMk h2).preimage_isClosed_of_isClosed (hC.prod hC).isClosed
    isClosed_diagonal
  convert h using 1
  ext p
  exact ⟨fun hp ↦ ⟨⟨hp.1, hp.2.1⟩, funext fun A ↦ congrArg (· A.val) hp.2.2⟩,
    fun hp ↦ ⟨hp.1.1, hp.1.2, Measure.ext_of_probabilityMeasureCodeIndex (congrFun hp.2)⟩⟩

end TauCeti
