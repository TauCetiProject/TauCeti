/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Group.ErgodicExtreme

/-!
# Transport along a normalizing action

Pushforward by each element of `K` preserves invariance and ergodicity under `U`.
A mixture of these images is invariant under `U`.

## References

The component argument in Margulis and Tomanov (1994), §10, uses this transport
property for the normalizer of the acting group.
-/

public section

open MeasureTheory Set Filter

namespace TauCeti

variable (U K X : Type*) [SMul U X] [Group K] [MulAction K X]

/-- Each element of `K` conjugates transformations from `U` back into `U`. -/
def NormalizesAction : Prop :=
  ∀ k : K, ∀ u : U, ∃ v : U, ∀ x : X, u • k • x = k • v • x

variable {U K X}

theorem normalizesAction_iff :
    NormalizesAction U K X ↔
      ∀ k : K, ∀ u : U, ∃ v : U, ∀ x : X, u • k • x = k • v • x := Iff.rfl

namespace NormalizesAction

/-- A family of transports for the action gives a normalizing action. -/
theorem of_forall_exists
    (h : ∀ k : K, ∀ u : U, ∃ v : U, ∀ x : X, u • k • x = k • v • x) :
    NormalizesAction U K X := normalizesAction_iff.mpr h

/-- Move a transformation of the original action through a normalizing element. -/
theorem exists_smul_eq (h : NormalizesAction U K X) (k : K) (u : U) :
    ∃ v : U, ∀ x : X, u • k • x = k • v • x := normalizesAction_iff.mp h k u

/-- A subgroup of the normalizer transports the restricted action. -/
theorem of_le_normalizer {G Y : Type*} [Group G] [MulAction G Y] {A B : Subgroup G}
    (h : B ≤ Subgroup.normalizer (A : Set G)) : NormalizesAction A B Y := by
  apply of_forall_exists
  intro b a
  have hi : b.val⁻¹ * a.val * (b.val⁻¹)⁻¹ ∈ A :=
    (Subgroup.mem_normalizer_iff.mp (h (B.inv_mem b.property)) a.val).mp a.property
  refine ⟨⟨_, hi⟩, fun y ↦ ?_⟩
  simp only [Subgroup.smul_def, inv_inv, mul_smul, smul_inv_smul]

variable [MeasurableSpace X] [MeasurableConstSMul K X] [MeasurableConstSMul U X]
  {μ : Measure X} (h : NormalizesAction U K X)

include h

omit [MeasurableConstSMul U X] in
/-- Pushforward by a normalizing element preserves invariance. -/
theorem invariant_map [SMulInvariantMeasure U X μ] (k : K) :
    SMulInvariantMeasure U X (μ.map (k • ·)) := by
  constructor
  intro u A hA
  obtain ⟨v, hv⟩ := h.exists_smul_eq k u
  simp only [(measurableEmbedding_const_smul k).map_apply, preimage_preimage, hv]
  exact SMulInvariantMeasure.measure_preimage_smul v (hA.preimage (measurable_const_smul k))

omit [MeasurableConstSMul U X] in
/-- Pushforward by a normalizing element preserves ergodicity. -/
theorem ergodic_map [ErgodicSMul U X μ] (k : K) : ErgodicSMul U X (μ.map (k • ·)) := by
  have := h.invariant_map (μ := μ) k
  constructor
  intro A hA he
  have hi (u : U) : (u • ·) ⁻¹' ((k • ·) ⁻¹' A) =ᵐ[μ] (k • ·) ⁻¹' A := by
    obtain ⟨v, hv⟩ := h.exists_smul_eq k⁻¹ u
    have hv' (x : X) : k • u • x = v • k • x := by
      simpa using congrArg (k • ·) (hv (k • x))
    filter_upwards [ae_of_ae_map (measurable_const_smul k).aemeasurable (he v)] with x hx
    simpa only [mem_preimage, hv'] using hx
  have hall := aeconst_of_forall_preimage_smul_ae_eq U
    (hA.preimage (measurable_const_smul k)).nullMeasurableSet hi
  rw [eventuallyEmptyOrUniv_iff] at hall ⊢
  simpa only [(measurableEmbedding_const_smul k).ae_map_iff, mem_preimage] using hall

variable [MeasurableSpace K] [MeasurableSMul₂ K X]

omit [MeasurableConstSMul K X] in
/-- Average over any finite distribution on the normalizing group. -/
theorem invariant_mixture [SFinite μ] [SMulInvariantMeasure U X μ] (m : Measure K) :
    SMulInvariantMeasure U X ((m.prod μ).map (fun p ↦ p.1 • p.2)) := by
  let f : K → X → X := (· • ·)
  have hf : Measurable (Function.uncurry f) := measurable_smul
  let κ : ProbabilityTheory.Kernel K X :=
    ⟨fun k ↦ μ.map (f k), TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hf⟩
  change SMulInvariantMeasure U X ((m.prod μ).map (Function.uncurry f))
  rw [Measure.map_uncurry_prod_eq_bind_map m μ hf.aemeasurable]
  exact TauCeti.MeasureTheory.smulInvariantMeasure_comp (κ := κ) (π := m)
    (Eventually.of_forall fun k ↦ h.invariant_map k)

end NormalizesAction

end TauCeti
