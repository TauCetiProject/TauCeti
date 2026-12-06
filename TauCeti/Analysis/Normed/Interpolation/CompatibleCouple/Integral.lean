/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple

/-!
# Bochner integrals of intersection-valued functions

For a Banach couple `(X₀, X₁)`, a function with values in the intersection `X₀ ∩ X₁` that is
Bochner integrable in both endpoint spaces has its sum-space integral in the intersection: the
pair of its two endpoint integrals is an element of `X₀ ∩ X₁` whose image in `X₀ + X₁` is the
sum-space integral (`TauCeti.CompatibleCouple.exists_fstToSum_interFst_eq_integral`).
-/

public section

open MeasureTheory

namespace TauCeti

namespace CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V}

/-- An intersection-valued function that is Bochner integrable in both endpoint spaces has its
sum-space integral in the intersection: the pair of its two endpoint integrals lies in `X₀ ∩ X₁`
and maps to the sum-space integral. -/
theorem exists_fstToSum_interFst_eq_integral [CompleteSpace X₀] [CompleteSpace X₁] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → C.inter}
    (h₀ : Integrable (fun a ↦ C.interFst (f a)) μ) (h₁ : Integrable (fun a ↦ C.interSnd (f a)) μ) :
    ∃ v : C.inter, C.fstToSum (C.interFst v) = ∫ a, C.fstToSum (C.interFst (f a)) ∂μ := by
  have hfst := (C.fstToSum.restrictScalars ℝ).integral_comp_comm h₀
  have hsnd := (C.sndToSum.restrictScalars ℝ).integral_comp_comm h₁
  simp only [ContinuousLinearMap.coe_restrictScalars', ← fstToSum_interFst] at hfst hsnd
  have hV : C.embed₀ (∫ a, C.interFst (f a) ∂μ) = C.embed₁ (∫ a, C.interSnd (f a) ∂μ) := by
    simpa using congrArg C.sumSpaceEmbed (hfst.symm.trans hsnd)
  exact ⟨⟨(_, _), C.mem_inter_iff.2 hV⟩, by rw [interFst_apply]; exact hfst.symm⟩

end CompatibleCouple

end TauCeti
