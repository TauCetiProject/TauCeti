/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Group.Convolution.Power

/-!
# Moments of convolutions

`MeasureTheory.Measure.integrable_id_conv_iff` states that the convolution of two nonzero finite
measures has a finite first moment exactly when both factors do. This allows an independent
summand with an infinite first moment to be detected from the law of the sum, without a moment
assumption on the other summand. More generally, `MeasureTheory.Measure.memLp_id_conv` says that
the convolution of two finite measures with finite `p`-th moments has a finite `p`-th moment: the
law of a sum of independent variables in `Lᵖ` is again in `Lᵖ`. For probability measures with
finite first moments, `MeasureTheory.Measure.integral_id_conv` says that the mean of the
convolution is the sum of the means. For probability measures on a
real inner product space with finite second moments, `MeasureTheory.Measure.integral_norm_sq_conv`
computes the second moment of the convolution: `E‖X + Y‖² = E‖X‖² + 2 ⟪E X, E Y⟫ + E‖Y‖²` for
independent `X` and `Y`.

For convolution powers, `MeasureTheory.Measure.integrable_mconvolutionPower_of_le_add` says that a
nonnegative measurable subadditive function, such as a length function on a group, that is
integrable under a finite measure `μ` is integrable under every convolution power of `μ`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace MeasureTheory.Measure

/-- A convolution of nonzero finite measures has an integrable identity exactly when both
factors do. -/
@[simp]
theorem integrable_id_conv_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    Integrable id (μ ∗ ν) ↔ Integrable id μ ∧ Integrable id ν := by
  let _ : NeZero μ := ⟨hμ⟩
  let _ : NeZero ν := ⟨hν⟩
  rw [Measure.conv, integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.prod_left_ae.exists
    obtain ⟨x, hx⟩ := h.prod_right_ae.exists
    exact ⟨integrable_add_const_iff.mp hy, integrable_const_add_iff.mp hx⟩
  · rintro ⟨hμ, hν⟩
    exact (hμ.comp_fst ν).add (hν.comp_snd μ)

/-- A convolution of finite measures with finite `p`-th moments has a finite `p`-th moment. -/
theorem memLp_id_conv {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {p : ENNReal} {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : MemLp id p μ) (hν : MemLp id p ν) : MemLp id p (μ ∗ ν) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact (hμ.comp_fst ν).add (hν.comp_snd μ)

/-- The mean of a convolution of probability measures with finite first moments is the sum of the
means: `E (X + Y) = E X + E Y` for independent `X ∼ μ` and `Y ∼ ν`. -/
theorem integral_id_conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ z, z ∂(μ ∗ ν) = ∫ x, x ∂μ + ∫ y, y ∂ν := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hconv : Integrable (fun z : E ↦ z) (μ ∗ ν) :=
    (integrable_id_conv_iff μ ν (IsProbabilityMeasure.ne_zero μ)
      (IsProbabilityMeasure.ne_zero ν)).2 ⟨hμ, hν⟩
  have h (x : E) : ∫ y, x + y ∂ν = x + ∫ y, y ∂ν := by
    rw [integral_add (integrable_const x) (g := fun y ↦ y) hν, integral_const, probReal_univ,
      one_smul]
  rw [integral_conv hconv]
  simp only [h]
  rw [integral_add (f := fun x ↦ x) hμ (integrable_const _), integral_const, probReal_univ,
    one_smul]

/-- The second moment of a convolution of probability measures with finite second moments:
`E‖X + Y‖² = E‖X‖² + 2 ⟪E X, E Y⟫ + E‖Y‖²` for independent `X ∼ μ` and `Y ∼ ν`. -/
theorem integral_norm_sq_conv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ∫ z, ‖z‖ ^ 2 ∂(μ ∗ ν) =
      ∫ x, ‖x‖ ^ 2 ∂μ + 2 * ⟪∫ x, x ∂μ, ∫ y, y ∂ν⟫ + ∫ y, ‖y‖ ^ 2 ∂ν := by
  have hμ1 : Integrable id μ := hμ.integrable one_le_two
  have hν1 : Integrable id ν := hν.integrable one_le_two
  have h1 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) (μ.prod ν) := by
    simpa using (hμ.integrable_norm_pow' (p := 2)).comp_fst ν
  have h2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) (μ.prod ν) := by
    simpa using (hν.integrable_norm_pow' (p := 2)).comp_snd μ
  have hinner : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) (μ.prod ν) :=
    (hμ1.norm.mul_prod hν1.norm).mono (by fun_prop)
      (.of_forall fun p ↦ by simpa using abs_real_inner_le_norm p.1 p.2)
  -- The cross term factors through the two means.
  have hcross : ∫ p, ⟪p.1, p.2⟫ ∂(μ.prod ν) = ⟪∫ x, x ∂μ, ∫ y, y ∂ν⟫ := by
    have hx (x : E) : ∫ y, ⟪x, y⟫ ∂ν = ⟪x, ∫ y, y ∂ν⟫ := integral_inner hν1 x
    rw [integral_prod _ hinner, integral_congr_ae (.of_forall hx)]
    simp_rw [real_inner_comm (∫ y, y ∂ν)]
    exact integral_inner hμ1 (∫ y, y ∂ν)
  have h12 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2 + 2 * ⟪p.1, p.2⟫) (μ.prod ν) :=
    h1.add (hinner.const_mul 2)
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [norm_add_sq_real]
  rw [integral_add h12 h2, integral_add h1 (hinner.const_mul 2),
    integral_fun_fst (fun x : E ↦ ‖x‖ ^ 2), integral_fun_snd (fun y : E ↦ ‖y‖ ^ 2),
    integral_const_mul, hcross]
  simp

/-- A nonnegative measurable function `ℓ` with `ℓ (a * b) ≤ ℓ a + ℓ b` that is integrable under a
finite measure `μ` is integrable under every convolution power of `μ`. -/
@[to_additive integrable_convolutionPower_of_le_add
  /-- A nonnegative measurable function `ℓ` with `ℓ (a + b) ≤ ℓ a + ℓ b` that is integrable under a
  finite measure `μ` is integrable under every convolution power of `μ`. -/]
theorem integrable_mconvolutionPower_of_le_add {α : Type*} [Monoid α] [MeasurableSpace α]
    [MeasurableMul₂ α] {μ : Measure α} [IsFiniteMeasure μ] {ℓ : α → ℝ} (hℓm : Measurable ℓ)
    (h0 : ∀ a, 0 ≤ ℓ a) (hmul : ∀ a b, ℓ (a * b) ≤ ℓ a + ℓ b) (hℓ : Integrable ℓ μ) (n : ℕ) :
    Integrable ℓ (μ.mconvolutionPower n) := by
  induction n with
  | zero => exact mconvolutionPower_zero μ ▸ integrable_dirac' hℓm.stronglyMeasurable (by simp)
  | succ n ih =>
    rw [mconvolutionPower_succ, Measure.mconv,
      integrable_map_measure hℓm.aestronglyMeasurable (by fun_prop)]
    refine ((ih.comp_fst μ).add (hℓ.comp_snd _)).mono'
      (hℓm.comp measurable_mul).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    simpa [abs_of_nonneg (h0 _)] using hmul p.1 p.2

end MeasureTheory.Measure
