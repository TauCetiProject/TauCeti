/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Normalizer
import TauCeti.MeasureTheory.Function.Lusin
import TauCeti.Probability.Kernel.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Compact sets of regular components

On a large compact set the equivalence relation of having the same
component probability is closed. This permits passage to limits for
pairs of points on different orbits.

## References

The choice of a compact set of components is used in the
opposite leaf argument of G. A. Margulis and G. M. Tomanov, *Invariant measures for actions
of unipotent groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [StandardBorelSpace X]

/-- On this set the component law is invariant, transforms exactly under
the normalizer, and has a closed equality relation. -/
structure IsComponentDomain (U : Subgroup G) (μ : Measure X) [IsFiniteMeasure μ]
    (C : Set X) : Prop where
  compact : IsCompact C
  smulInvariantMeasure_actionComponentKernel :
    ∀ x ∈ C, SMulInvariantMeasure U X (actionComponentKernel U μ x)
  equivariant : ∀ x ∈ C, ∀ g ∈ Subgroup.normalizer (U : Set G),
    g • x ∈ C → (actionComponentKernel U μ x).map (g • ·) = actionComponentKernel U μ (g • x)
  isClosed_setOf_actionComponentKernel_eq :
    IsClosed {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧
    actionComponentKernel U μ p.1 = actionComponentKernel U μ p.2}

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [PolishSpace X]
  [BorelSpace X] [ContinuousSMul G X]
  {U : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]

/-- The compact domain may have arbitrarily small complement. -/
theorem _root_.IsClosed.exists_isComponentDomain (hU : IsClosed (U : Set G)) (μ : Measure X)
    [IsFiniteMeasure μ] [SMulInvariantMeasure U X μ] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set X, IsComponentDomain U μ C ∧ μ Cᶜ < ε := by
  obtain ⟨Q, hQ, he⟩ := hU.exists_conull_normalizer_equivariant μ
  have : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hi := ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := U) (μ := μ)
  let κ := actionComponentKernel U μ
  let F := MeasureTheory.probabilityMeasureCode ∘
    (κ.probabilityMeasure (mβ := aeSMulInvariants U μ))
  have hF : Measurable F := MeasureTheory.measurable_probabilityMeasureCode.comp
    ((κ.measurable_probabilityMeasure (mβ := aeSMulInvariants U μ)).mono aeSMulInvariants_le le_rfl)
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
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Function.comp_apply,
    Set.mem_preimage,
    Set.mem_diagonal_iff, F, MeasureTheory.probabilityMeasureCode_injective.eq_iff,
    ← ProbabilityMeasure.toMeasure_injective.eq_iff, Kernel.probabilityMeasure_toMeasure,
    κ, and_assoc]

end TauCeti
