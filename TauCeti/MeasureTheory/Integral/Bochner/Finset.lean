/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bochner integrals of finite sums

Opposite integrals of integrable functions remain opposite after taking finite sums, and the
integral of a real linear combination `∑ wᵢ Yᵢ` is the dot product of `w` with the vector of
integrals, as is the mean of the affine error `ψ − c − ∑ wᵢ Yᵢ` under a probability measure.
The step function `c + ∑ aⱼ 1_{Sⱼ}` on measurable sets `Sⱼ` integrates to
`c μ(univ) + ∑ aⱼ μ(Sⱼ)` under a finite measure.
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

/-- The integral of the linear combination `∑ wᵢ Yᵢ` of integrable `Yᵢ` is `w ⬝ᵥ (∫ Yᵢ)ᵢ`. -/
theorem integral_sum_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hY : ∀ i, Integrable (Y i) P) (w : ι → ℝ) :
    ∫ ω, ∑ i, w i * Y i ω ∂P = w ⬝ᵥ fun i ↦ ∫ ω, Y i ω ∂P := by
  rw [integral_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)]
  simp [dotProduct, integral_const_mul]

/-- Under a probability measure, the mean of the error `ψ − c − ∑ wᵢ Yᵢ` of an affine
predictor is `∫ ψ − c − w ⬝ᵥ (∫ Yᵢ)ᵢ`. -/
theorem integral_sub_sub_sum_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hY : ∀ i, Integrable (Y i) P) {ψ : Ω → ℝ}
    (hψ : Integrable ψ P) (c : ℝ) (w : ι → ℝ) :
    ∫ ω, (ψ ω - c - ∑ i, w i * Y i ω) ∂P = (∫ ω, ψ ω ∂P) - c - w ⬝ᵥ fun i ↦ ∫ ω, Y i ω ∂P := by
  rw [integral_sub (f := fun ω ↦ ψ ω - c) (hψ.sub (integrable_const c))
      (integrable_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)),
    integral_sub hψ (integrable_const c), integral_sum_mul hY]
  simp

/-- Under a finite measure, the step function `c + ∑ aⱼ 1_{Sⱼ}` on measurable sets `Sⱼ`
integrates to `c μ(univ) + ∑ aⱼ μ(Sⱼ)`. -/
theorem integral_const_add_sum_mul_indicator {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (c : ℝ) (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω}
    (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    ∫ ω, (c + ∑ j ∈ s, a j * (S j).indicator 1 ω) ∂μ =
      c * μ.real Set.univ + ∑ j ∈ s, a j * μ.real (S j) := by
  have hint : ∀ j ∈ s, Integrable (fun ω ↦ a j * (S j).indicator (1 : Ω → ℝ) ω) μ := fun j hj ↦
    ((integrable_const (1 : ℝ)).indicator (hS j hj)).const_mul (a j)
  rw [integral_add (integrable_const c) (integrable_finsetSum s hint), integral_const,
    integral_finsetSum s hint, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hS j hj)]

end MeasureTheory
