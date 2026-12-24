/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Group.Prod
import TauCeti.Dynamics.Ergodic.Action.Map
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

universe u

variable (U : Type u) (K X : Type*) [SMul U X] [Group K] [MulAction K X]

/-- Each element of `K` conjugates transformations from `U` back into `U`. -/
def NormalizesAction : Prop :=
  ∀ k : K, ∀ u : U, ∃ v : U, ∀ x : X, u • k • x = k • v • x

variable {U K X}

theorem normalizesAction_iff :
    NormalizesAction U K X ↔
      ∀ k : K, ∀ u : U, ∃ v : U, ∀ x : X, u • k • x = k • v • x := Iff.rfl

namespace NormalizesAction

/-- A subgroup of the normalizer transports the restricted action. -/
theorem of_le_normalizer {G Y : Type*} [Group G] [MulAction G Y] {A B : Subgroup G}
    (h : B ≤ Subgroup.normalizer (A : Set G)) : NormalizesAction A B Y := by
  apply normalizesAction_iff.mpr
  intro b a
  have hi : b.val⁻¹ * a.val * (b.val⁻¹)⁻¹ ∈ A :=
    (Subgroup.mem_normalizer_iff.mp (h (B.inv_mem b.property)) a.val).mp a.property
  refine ⟨⟨_, hi⟩, fun y ↦ ?_⟩
  simp only [Subgroup.smul_def, inv_inv, mul_smul, smul_inv_smul]

/-- The pairs of transformations related by conjugation project onto both copies of `U`.
This permits different elements of `U` to act by the same transformation. -/
private theorem exists_surjective_pair (h : NormalizesAction U K X) (k : K) :
    ∃ (R : Type u) (l r : R → U), Function.Surjective l ∧ Function.Surjective r ∧
      ∀ i (x : X), k • l i • x = r i • k • x := by
  let R := {p : U × U // ∀ x : X, k • p.1 • x = p.2 • k • x}
  refine ⟨R, fun p ↦ p.val.1, fun p ↦ p.val.2, ?_, ?_, fun p ↦ p.property⟩
  · intro u
    obtain ⟨v, hv⟩ := normalizesAction_iff.mp h k⁻¹ u
    refine ⟨⟨(u, v), fun x ↦ ?_⟩, rfl⟩
    simpa using congrArg (k • ·) (hv (k • x))
  · intro v
    obtain ⟨u, hu⟩ := normalizesAction_iff.mp h k v
    exact ⟨⟨(u, v), fun x ↦ (hu x).symm⟩, rfl⟩

variable [MeasurableSpace X] [MeasurableConstSMul K X] [MeasurableConstSMul U X]
  {μ : Measure X} (h : NormalizesAction U K X)

include h

omit [MeasurableConstSMul U X] in
/-- Pushforward by a normalizing element preserves invariance. -/
theorem smulInvariantMeasure_map [SMulInvariantMeasure U X μ] (k : K) :
    SMulInvariantMeasure U X (μ.map (k • ·)) := by
  obtain ⟨R, l, r, hl, hr, hk⟩ := h.exists_surjective_pair k
  let : SMul R X := ⟨fun i x ↦ l i • x⟩
  have he := MeasurableEmbedding.id.smulInvariantMeasure_map_iff_of_surjective
    (ν := μ) hl (fun _ _ ↦ rfl)
  rw [Measure.map_id] at he
  exact ((measurableEmbedding_const_smul k).smulInvariantMeasure_map_iff_of_surjective
    hr hk).mpr (he.mp inferInstance)

omit [MeasurableConstSMul U X] in
/-- Pushforward by a normalizing element preserves ergodicity. -/
theorem ergodicSMul_map [ErgodicSMul U X μ] (k : K) : ErgodicSMul U X (μ.map (k • ·)) := by
  obtain ⟨R, l, r, hl, hr, hk⟩ := h.exists_surjective_pair k
  let : SMul R X := ⟨fun i x ↦ l i • x⟩
  have he := MeasurableEmbedding.id.ergodicSMul_map_iff_of_surjective
    (ν := μ) hl (fun _ _ ↦ rfl)
  rw [Measure.map_id] at he
  exact ((measurableEmbedding_const_smul k).ergodicSMul_map_iff_of_surjective
    hr hk).mpr (he.mp inferInstance)

variable [MeasurableSpace K] [MeasurableSMul₂ K X]

open scoped ProbabilityTheory in
omit [MeasurableConstSMul K X] in
/-- For any measure on the normalizing group, the action map sends its product
with the original measure to a measure invariant under the original action. -/
theorem smulInvariantMeasure_map_prod [SFinite μ] [SMulInvariantMeasure U X μ] (m : Measure K) :
    SMulInvariantMeasure U X ((m.prod μ).map (fun p ↦ p.1 • p.2)) := by
  let f : K → X → X := (· • ·)
  have hf : Measurable (Function.uncurry f) := measurable_smul
  let κ : ProbabilityTheory.Kernel K X :=
    ⟨fun k ↦ μ.map (f k), TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hf⟩
  have he : (fun p : K × X ↦ p.1 • p.2) = Function.uncurry f := by
    simp only [Function.uncurry_def, f]
  have hκ : m.bind (fun k ↦ μ.map (f k)) = κ ∘ₘ m := by
    simp only [κ, ProbabilityTheory.Kernel.coe_mk]
  rw [he, Measure.map_uncurry_prod_eq_bind_map m μ hf.aemeasurable, hκ]
  exact TauCeti.MeasureTheory.smulInvariantMeasure_comp (κ := κ) (π := m)
    (Eventually.of_forall fun k ↦ h.smulInvariantMeasure_map k)

end NormalizesAction

end TauCeti
