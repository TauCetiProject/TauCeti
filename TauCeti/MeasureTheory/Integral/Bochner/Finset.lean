/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.Order.BigOperators.Indicator

/-!
# Bochner integrals of finite sums

Opposite integrals of integrable functions remain opposite after taking finite sums, the integral
of `c - f` is `c` times the mass minus `∫ f`, and the integral of a real linear combination
`∑ wᵢ Yᵢ` is the dot product of `w` with the vector of integrals, as is the mean of the affine
error `ψ − c − ∑ wᵢ Yᵢ` under a probability measure.
The step function `c + ∑ aⱼ 1_{Sⱼ}` on measurable sets `Sⱼ` is measurable, and under a finite
measure it is integrable with integral `c μ(univ) + ∑ aⱼ μ(Sⱼ)`; in particular, under a
probability measure the lower layer-cake step function `a + ∑_{j < k} h μ(a + (j + 1) h ≤ g)` of
an integrable `g ≥ a` is at most `∫ g dμ`.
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

/-- Under a finite measure, the integral of `c - f` is `μ.real univ • c - ∫ f`. -/
theorem integral_const_sub {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E}
    (hf : Integrable f μ) (c : E) : ∫ ω, (c - f ω) ∂μ = μ.real Set.univ • c - ∫ ω, f ω ∂μ := by
  rw [integral_sub (integrable_const c) hf, integral_const]

/-- Under a probability measure, the sum over `s` of the integrals of `c - X i` is `s.card • c`
minus the sum of the integrals of `X i`. -/
theorem sum_integral_const_sub {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → E} {s : Finset ι}
    (hX : ∀ i ∈ s, Integrable (X i) μ) (c : E) :
    ∑ i ∈ s, ∫ ω, (c - X i ω) ∂μ = s.card • c - ∑ i ∈ s, ∫ ω, X i ω ∂μ := by
  have hint (i : ι) (hi : i ∈ s) : ∫ ω, (c - X i ω) ∂μ = c - ∫ ω, X i ω ∂μ := by
    rw [integral_const_sub (hX i hi), probReal_univ, one_smul]
  rw [Finset.sum_congr rfl hint, Finset.sum_sub_distrib, Finset.sum_const]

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

/-- The step function `c + ∑ aⱼ 1_{Sⱼ}` on measurable sets `Sⱼ` is measurable. -/
theorem measurable_const_add_sum_mul_indicator {Ω ι : Type*} [MeasurableSpace Ω] (c : ℝ)
    (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω} (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    Measurable fun ω ↦ c + ∑ j ∈ s, a j * (S j).indicator 1 ω :=
  measurable_const.add <| Finset.measurable_sum s fun j hj ↦
    (measurable_const.indicator (hS j hj)).const_mul (a j)

/-- Under a finite measure, each summand `aⱼ 1_{Sⱼ}` of a step function on measurable sets is
integrable. -/
private theorem integrable_mul_indicator_one {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω}
    (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    ∀ j ∈ s, Integrable (fun ω ↦ a j * (S j).indicator (1 : Ω → ℝ) ω) μ := fun j hj ↦
  ((integrable_const (1 : ℝ)).indicator (hS j hj)).const_mul (a j)

/-- Under a finite measure, the step function `c + ∑ aⱼ 1_{Sⱼ}` on measurable sets `Sⱼ` is
integrable. -/
theorem integrable_const_add_sum_mul_indicator {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ) (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω}
    (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    Integrable (fun ω ↦ c + ∑ j ∈ s, a j * (S j).indicator 1 ω) μ :=
  (integrable_const c).add (integrable_finsetSum s (integrable_mul_indicator_one μ s a hS))

/-- Under a finite measure, the step function `c + ∑ aⱼ 1_{Sⱼ}` on measurable sets `Sⱼ`
integrates to `c μ(univ) + ∑ aⱼ μ(Sⱼ)`. -/
theorem integral_const_add_sum_mul_indicator {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (c : ℝ) (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω}
    (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    ∫ ω, (c + ∑ j ∈ s, a j * (S j).indicator 1 ω) ∂μ =
      c * μ.real Set.univ + ∑ j ∈ s, a j * μ.real (S j) := by
  have hint := integrable_mul_indicator_one μ s a hS
  rw [integral_add (integrable_const c) (integrable_finsetSum s hint), integral_const,
    integral_finsetSum s hint, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hS j hj)]

/-- Under a probability measure, the lower layer-cake step function of a measurable integrable
`g ≥ a` at the levels `a + (j + 1) h` integrates to at most `∫ g dμ`:
`a + ∑_{j < k} h μ(a + (j + 1) h ≤ g) ≤ ∫ g dμ`. -/
theorem add_sum_mul_measureReal_le_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hgm : Measurable g) (hgi : Integrable g μ) {a h : ℝ}
    (ha : ∀ᵐ ω ∂μ, a ≤ g ω) (hh : 0 < h) (k : ℕ) :
    a + ∑ j ∈ Finset.range k, h * μ.real (g ⁻¹' Set.Ici (a + (j + 1) * h)) ≤ ∫ ω, g ω ∂μ := by
  have hS (j : ℕ) : MeasurableSet (g ⁻¹' Set.Ici (a + (j + 1) * h)) := hgm measurableSet_Ici
  have := integral_const_add_sum_mul_indicator μ a (Finset.range k) (fun _ ↦ h)
    fun j _ ↦ hS j
  rw [probReal_univ, mul_one] at this
  rw [← this]
  refine integral_mono_ae (integrable_const_add_sum_mul_indicator μ a _ _ fun j _ ↦ hS j) hgi
    (ha.mono fun ω hω ↦ ?_)
  have := TauCeti.add_sum_mul_indicator_preimage_Ici_le g ω hh k a
  rwa [max_eq_left hω] at this

end MeasureTheory
