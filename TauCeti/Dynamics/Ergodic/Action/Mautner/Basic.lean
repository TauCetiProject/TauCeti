/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Decomposition
public import TauCeti.Dynamics.Ergodic.Action.Mautner.Event
public import TauCeti.Dynamics.Ergodic.Action.TimeMap

/-!
# The Mautner phenomenon for ergodic components

If conjugation by elements of a group contracts a measure-preserving transformation
to the identity, then this transformation preserves every invariant event up to a
null set. Thus it preserves almost every component for that group.

## References

G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TauCeti

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] {μ : Measure X}

variable {A : Subgroup G} [SMulInvariantMeasure A X μ]
  [TopologicalSpace G] [TopologicalSpace X] [BorelSpace X] [ContinuousSMul G X] [IsFiniteMeasure μ]

/-- If each element of `U` contracts under conjugation by a sequence in `A`, every
almost invariant event for `A` is almost invariant for `U`. The sequence may depend
on the element. -/
theorem aeSMulInvariants_le_of_tendsto_conj {U : Subgroup G} [SMulInvariantMeasure U X μ]
    (h : ∀ u : U, ∃ a : ℕ → A,
      Tendsto (fun n ↦ (a n : G) * (u : G) * (a n : G)⁻¹) atTop (𝓝 1)) :
    aeSMulInvariants A μ ≤ aeSMulInvariants U μ := by
  intro s hs
  refine measurableSet_aeSMulInvariants.mpr ⟨(measurableSet_aeSMulInvariants.mp hs).1, ?_⟩
  intro u
  obtain ⟨a, ha⟩ := h u
  exact preimage_smul_ae_eq_of_tendsto_conj (u := (u : G)) a
    (fun b ↦ measurePreserving_smul b μ)
    (Eventually.of_forall fun x ↦ by simpa only [one_smul] using ha.smul_const x)
    (measurePreserving_smul u μ) hs

/-- **Mautner invariance of ergodic components.** Suppose `A` and `U` preserve a finite
measure. If elements of `A` contract each element of `U` by conjugation, almost every
component for `A` is both `A`-ergodic and `U`-invariant. For the expanding subgroup
of a single element, use its negative powers as the contracting sequence. -/
theorem ae_ergodicSMul_and_smulInvariantMeasure_actionComponentKernel_of_tendsto_conj
    [StandardBorelSpace X] [HasOuterApproxClosed X] {U : Subgroup G} [SMulInvariantMeasure U X μ]
    [FirstCountableTopology A] [TopologicalSpace.SeparableSpace A]
    [FirstCountableTopology U] [TopologicalSpace.SeparableSpace U]
    (h : ∀ u : U, ∃ a : ℕ → A,
      Tendsto (fun n ↦ (a n : G) * (u : G) * (a n : G)⁻¹) atTop (𝓝 1)) :
    ∀ᵐ x ∂μ, ErgodicSMul A X (actionComponentKernel A μ x) ∧
      SMulInvariantMeasure U X (actionComponentKernel A μ x) := by
  exact ae_ergodicSMul_actionComponentKernel_of_continuousSMul.and
    (ae_smulInvariantMeasure_actionComponentKernel_of_le (aeSMulInvariants_le_of_tendsto_conj h))

/-- For a single symmetry `b`, disintegration gives ergodic measures for the actual map
`x ↦ b • x`. Almost every component retains all symmetries that conjugation by
integer powers of `b` contracts. The powers can have either sign. -/
theorem ae_ergodic_and_smulInvariantMeasure_actionComponentKernel_of_tendsto_zpow_conj
    [StandardBorelSpace X] [HasOuterApproxClosed X]
    {U : Subgroup G} [SMulInvariantMeasure U X μ]
    [FirstCountableTopology U] [TopologicalSpace.SeparableSpace U]
    {b : G} (hb : MeasurePreserving (b • ·) μ μ)
    (h : ∀ u : U, ∃ k : ℕ → ℤ,
      Tendsto (fun n ↦ b ^ k n * (u : G) * (b ^ k n)⁻¹) atTop (𝓝 1)) :
    ∀ᵐ x ∂μ, Ergodic (b • ·) (actionComponentKernel (Subgroup.zpowers b) μ x) ∧
      SMulInvariantMeasure U X (actionComponentKernel (Subgroup.zpowers b) μ x) := by
  have := hb.smulInvariantMeasure_zpowers
  have hi := ae_smulInvariantMeasure_actionComponentKernel_of_le
    (aeSMulInvariants_le_of_tendsto_conj (μ := μ) (A := Subgroup.zpowers b) (U := U)
      fun u ↦ by
        obtain ⟨k, hk⟩ := h u
        exact ⟨fun n ↦ ⟨b ^ k n, Subgroup.zpow_mem_zpowers b (k n)⟩, hk⟩)
  filter_upwards [ae_ergodicSMul_actionComponentKernel (G := Subgroup.zpowers b) (μ := μ), hi]
    with x he hU
  exact ⟨ErgodicSMul.ergodic_of_zpowers, hU⟩

end TauCeti
