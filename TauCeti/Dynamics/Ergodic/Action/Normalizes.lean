/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.UniversalComponents
public import TauCeti.Dynamics.Ergodic.Action.ErgodicIntersection
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Action

/-!
# Transport along a normalizing action

A normalizing transformation sends an ergodic probability to another
ergodic probability. A mixture of these images is invariant under the
original action. It need not be invariant under the normalizer.
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti ProbabilityTheory

namespace TauCeti

variable (U K X : Type*) [Group U] [Group K] [MulAction U X] [MulAction K X]

/-- Each element of `K` conjugates transformations from `U` back into `U`. -/
def NormalizesAction : Prop :=
  ∀ k : K, ∀ u : U, ∃ v : U, ∀ x : X, u • k • x = k • v • x

variable {U K X}

namespace NormalizesAction

theorem of_le_normalizer {G Y : Type*} [Group G] [MulAction G Y] {A B : Subgroup G}
    (h : B ≤ Subgroup.normalizer (A : Set G)) : NormalizesAction A B Y := by
  intro b a
  have hi : b.val⁻¹ * a.val * (b.val⁻¹)⁻¹ ∈ A :=
    (Subgroup.mem_normalizer_iff.mp (h (B.inv_mem b.property)) a.val).mp a.property
  refine ⟨⟨_, hi⟩, fun y ↦ ?_⟩
  change a.val • b.val • y = b.val • (b.val⁻¹ * a.val * (b.val⁻¹)⁻¹) • y
  simp [mul_smul]

variable [MeasurableSpace X] [MeasurableConstSMul K X] [MeasurableConstSMul U X]
  {μ : Measure X} (h : NormalizesAction U K X)

include h

omit [MeasurableConstSMul U X] in
theorem invariant_map [SMulInvariantMeasure U X μ] (k : K) :
    SMulInvariantMeasure U X (μ.map (k • ·)) := by
  constructor
  intro u A _
  obtain ⟨v, hv⟩ := h k u
  simp only [(measurableEmbedding_const_smul k).map_apply, preimage_preimage, hv]
  exact measure_preimage_smul μ v ((k • ·) ⁻¹' A)

omit [MeasurableConstSMul U X] in
theorem ergodic_map [ErgodicSMul U X μ] (k : K) : ErgodicSMul U X (μ.map (k • ·)) := by
  have := h.invariant_map (μ := μ) k
  constructor
  intro A hA he
  have hi (u : U) : (u • ·) ⁻¹' ((k • ·) ⁻¹' A) =ᵐ[μ] (k • ·) ⁻¹' A := by
    obtain ⟨v, hv⟩ := h k⁻¹ u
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
  constructor
  intro u A hA
  have hf : Measurable (fun p : K × X ↦ p.1 • p.2) := measurable_smul
  rw [Measure.map_apply hf (hA.preimage (measurable_const_smul u)),
    Measure.map_apply hf hA, Measure.prod_apply
      ((hA.preimage (measurable_const_smul u)).preimage hf),
    Measure.prod_apply (hA.preimage hf)]
  apply lintegral_congr
  intro k
  obtain ⟨v, hv⟩ := h k u
  simp only [preimage_preimage, hv]
  exact measure_preimage_smul μ v ((k • ·) ⁻¹' A)

end NormalizesAction

end TauCeti
