/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Decomposition
public import TauCeti.Dynamics.Ergodic.Action.MautnerEvent

/-!
# The Mautner phenomenon for ergodic components

If conjugation by elements of a group contracts a measure-preserving transformation
to the identity, then this transformation preserves every invariant event up to a
null set. Thus it preserves almost every component for that group.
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
theorem ae_ergodicSMul_and_smulInvariantMeasure_of_tendsto_conj
    [StandardBorelSpace X] [HasOuterApproxClosed X] {U : Subgroup G} [SMulInvariantMeasure U X μ]
    [FirstCountableTopology A] [TopologicalSpace.SeparableSpace A]
    [FirstCountableTopology U] [TopologicalSpace.SeparableSpace U]
    (h : ∀ u : U, ∃ a : ℕ → A,
      Tendsto (fun n ↦ (a n : G) * (u : G) * (a n : G)⁻¹) atTop (𝓝 1)) :
    ∀ᵐ x ∂μ, ErgodicSMul A X (actionComponentKernel A μ x) ∧
      SMulInvariantMeasure U X (actionComponentKernel A μ x) := by
  exact ae_ergodicSMul_actionComponentKernel_of_continuousSMul.and
    (ae_smulInvariantMeasure_actionComponentKernel_of_le (aeSMulInvariants_le_of_tendsto_conj h))

section Cyclic

variable {H Y : Type*} [Group H] [MeasurableSpace Y] [MulAction H Y]
  [MeasurableConstSMul H Y] {ν : Measure Y} {b : H}

/-- If a group element preserves a measure, so does the cyclic group it generates. -/
theorem _root_.MeasureTheory.MeasurePreserving.smulInvariantMeasure_zpowers
    (hb : MeasurePreserving (b • ·) ν ν) : SMulInvariantMeasure (Subgroup.zpowers b) Y ν := by
  have hp (n : ℕ) : MeasurePreserving (b ^ n • ·) ν ν := by
    simpa only [smul_iterate] using hb.iterate n
  refine ⟨fun c s hs ↦ ?_⟩
  have hc : MeasurePreserving (c.val • ·) ν ν := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp c.property
    rw [← hk]
    cases k with
    | ofNat n => simpa using hp n
    | negSucc n =>
      rw [zpow_negSucc]
      exact MeasurePreserving.symm (MeasurableEquiv.smul _) (hp (n + 1))
  exact hc.measure_preimage hs.nullMeasurableSet

/-- Ergodicity of a cyclic group action gives ergodicity of its generator. -/
theorem _root_.ErgodicSMul.ergodic_of_zpowers [ErgodicSMul (Subgroup.zpowers b) Y ν] :
    Ergodic (b • ·) ν := by
  let a : Subgroup.zpowers b := ⟨b, Subgroup.mem_zpowers b⟩
  refine ⟨measurePreserving_smul a ν, ⟨fun s hs hi ↦ ?_⟩⟩
  have ha : a⁻¹ ∈ MulAction.aestabilizer (Subgroup.zpowers b) ν s := by
    rw [MulAction.mem_aestabilizer, ← preimage_smul]
    exact hi
  apply MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq (Subgroup.zpowers b) hs
  intro c
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp c.property
  have hc : a ^ k = c := Subtype.ext hk
  rw [preimage_smul, ← MulAction.mem_aestabilizer, ← hc, ← inv_zpow]
  exact Subgroup.zpow_mem _ ha k

end Cyclic

/-- For a single symmetry `b`, disintegration gives ergodic measures for the actual map
`x ↦ b • x`. Almost every component retains all symmetries that conjugation by
integer powers of `b` contracts. The powers can have either sign. -/
theorem ae_ergodic_and_smulInvariantMeasure_of_tendsto_pow_conj
    [StandardBorelSpace X] [HasOuterApproxClosed X]
    {U : Subgroup G} [SMulInvariantMeasure U X μ]
    [FirstCountableTopology (U : Set G)] [TopologicalSpace.SeparableSpace (U : Set G)]
    {b : G} (hb : MeasurePreserving (b • ·) μ μ)
    (h : ∀ u : U, ∃ k : ℕ → ℤ,
      Tendsto (fun n ↦ b ^ k n * (u : G) * (b ^ k n)⁻¹) atTop (𝓝 1)) :
    ∀ᵐ x ∂μ, Ergodic (b • ·) (actionComponentKernel (Subgroup.zpowers b) μ x) ∧
      SMulInvariantMeasure U X (actionComponentKernel (Subgroup.zpowers b) μ x) := by
  have := hb.smulInvariantMeasure_zpowers
  have : FirstCountableTopology U := inferInstanceAs (FirstCountableTopology (U : Set G))
  have : TopologicalSpace.SeparableSpace U :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (U : Set G))
  have hi := ae_smulInvariantMeasure_actionComponentKernel_of_le
    (aeSMulInvariants_le_of_tendsto_conj (μ := μ) (A := Subgroup.zpowers b) (U := U)
      fun u ↦ by
        obtain ⟨k, hk⟩ := h u
        exact ⟨fun n ↦ ⟨b ^ k n, Subgroup.zpow_mem_zpowers b (k n)⟩, hk⟩)
  filter_upwards [ae_ergodicSMul_actionComponentKernel (G := Subgroup.zpowers b) (μ := μ), hi]
    with x he hU
  exact ⟨ErgodicSMul.ergodic_of_zpowers, hU⟩

end TauCeti
