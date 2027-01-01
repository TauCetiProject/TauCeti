/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Equivariance
public import TauCeti.MeasureTheory.Group.Translation.Stabilizer
import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Component probabilities at points related by a normalizer

If a normalizing transformation maps one typical point to another,
it transports the first component probability to the second.

## References

The return to a conull set under the normalizer is used in the
opposite leaf argument of G. A. Margulis and G. M. Tomanov, *Invariant measures for actions
of unipotent groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
-/

public section

open MeasureTheory Set Filter TauCeti

namespace IsClosed

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [MulAction G X] [TopologicalSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ContinuousSMul G X]
  {U : Subgroup G} (hU : IsClosed (U : Set G)) (μ : Measure X)

include hU

/-- On a conull set `Q`, if `k` normalizes `U` and `x, k • x ∈ Q`, the component at
`k • x` is the image under `k` of the component at `x`. The points can belong to
different ergodic components. -/
theorem exists_conull_forall_mem_normalizer_map_actionComponentKernel_eq
    [IsFiniteMeasure μ] [SMulInvariantMeasure U X μ] :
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
  obtain ⟨Q, hQ, he⟩ :=
    h.exists_conull_forall_map_actionComponentKernel_eq μ (Measure.haar : Measure K)
  exact ⟨Q, hQ, fun x hx k hk ↦ he x hx ⟨k, hk⟩⟩

/-- For an ergodic probability, every return to the conull set by a
normalizing element is a symmetry of the probability. -/
theorem exists_conull_forall_mem_smulStabilizer [IsProbabilityMeasure μ] [ErgodicSMul U X μ] :
    ∃ Q : Set X, (∀ᵐ x ∂μ, x ∈ Q) ∧ ∀ x ∈ Q, ∀ k ∈ Subgroup.normalizer (U : Set G),
      k • x ∈ Q → k ∈ μ.smulStabilizer G := by
  obtain ⟨Q, hQ, he⟩ := hU.exists_conull_forall_mem_normalizer_map_actionComponentKernel_eq μ
  refine ⟨{x ∈ Q | actionComponentKernel U μ x = μ},
    hQ.and (ErgodicSMul.ae_actionComponentKernel_eq (M := U) inferInstance), fun x hx k hk hy ↦ ?_⟩
  have h := he x hx.1 k hk hy.1
  rw [hx.2, hy.2] at h
  exact Measure.mem_smulStabilizer_iff_map_eq.mpr h

end IsClosed
