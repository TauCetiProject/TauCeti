/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Signed identities for finite sums of Bochner integrals

Opposite integrals of integrable functions remain opposite after taking finite sums.
-/

public section

namespace MeasureTheory

/-- Integrability and a signed integral identity are preserved under finite sums. -/
theorem integral_finsetSum_eq_neg_of_integral_eq_neg
    {A ι V : Type*} [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure A} {L R : ι → A → V} {s : Finset ι}
    (h : ∀ i ∈ s, Integrable (L i) μ ∧ Integrable (R i) μ ∧
      ∫ x, L i x ∂μ = -∫ x, R i x ∂μ) :
    Integrable (fun x ↦ ∑ i ∈ s, L i x) μ ∧
      Integrable (fun x ↦ ∑ i ∈ s, R i x) μ ∧
      ∫ x, ∑ i ∈ s, L i x ∂μ = -∫ x, ∑ i ∈ s, R i x ∂μ := by
  refine ⟨integrable_finsetSum _ fun i hi ↦ (h i hi).1,
    integrable_finsetSum _ fun i hi ↦ (h i hi).2.1, ?_⟩
  rw [integral_finsetSum _ fun i hi ↦ (h i hi).1,
    integral_finsetSum _ fun i hi ↦ (h i hi).2.1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ (h i hi).2.2

end MeasureTheory
