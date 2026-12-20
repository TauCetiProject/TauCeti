/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Covariance
public import TauCeti.MeasureTheory.Group.TranslationStabilizer
import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Component probabilities at points related by a normalizer

If a normalizing transformation maps one typical point to another,
it transports the first component probability to the second.
-/

public section

open MeasureTheory Set Filter TauCeti

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [MulAction G X] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ContinuousSMul G X] [StandardBorelSpace X] [HasOuterApproxClosed X]
  {U : Subgroup G} (hU : IsClosed (U : Set G)) (μ : Measure X)

include hU

/-- The equality holds on all pairs in the chosen set, including pairs
from different ergodic components. -/
theorem exists_conull_normalizer_covariant [IsFiniteMeasure μ] [SMulInvariantMeasure U X μ] :
    ∃ Q : Set X, (∀ᵐ x ∂μ, x ∈ Q) ∧ ∀ x ∈ Q, ∀ k ∈ Subgroup.normalizer (U : Set G),
      k • x ∈ Q → (actionComponentKernel U μ x).map (k • ·) =
        actionComponentKernel U μ (k • x) := by
  let K := Subgroup.normalizer (U : Set G)
  have hc : IsClosed (K : Set G) := Subgroup.isClosed_normalizer hU
  let : LocallyCompactSpace K := hc.locallyCompactSpace
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have h : NormalizesAction U K X := .of_le_normalizer le_rfl
  obtain ⟨Q, hQ, he⟩ := h.exists_conull_covariant μ (Measure.haar : Measure K)
  exact ⟨Q, hQ, fun x hx k hk ↦ he x hx ⟨k, hk⟩⟩

/-- For an ergodic probability, every return to the conull set by a
normalizing element is a symmetry of the probability. -/
theorem exists_conull_normalizer_returns [IsProbabilityMeasure μ] [ErgodicSMul U X μ] :
    ∃ Q : Set X, (∀ᵐ x ∂μ, x ∈ Q) ∧ ∀ x ∈ Q, ∀ k ∈ Subgroup.normalizer (U : Set G),
      k • x ∈ Q → k ∈ μ.smulStabilizer G := by
  obtain ⟨Q, hQ, he⟩ := exists_conull_normalizer_covariant hU μ
  refine ⟨{x ∈ Q | actionComponentKernel U μ x = μ},
    hQ.and (ErgodicSMul.ae_actionComponentKernel_eq (M := U) inferInstance), fun x hx k hk hy ↦ ?_⟩
  have h := he x hx.1 k hk hy.1
  rw [hx.2, hy.2] at h
  exact Measure.mem_smulStabilizer.mpr ⟨(continuous_const_smul k).measurable, h⟩

end TauCeti
