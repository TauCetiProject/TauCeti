/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.PositiveDefinite.Kernel.RandomFourier.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.PositiveDefinite.Kernel.RandomFourier.Uniform
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Checks for random Fourier features

* **The phases.** `uniformMeasure 0 (2π)` is normalized Lebesgue measure on the closed interval
  `[0, 2π]`; it is a probability measure, gives mass `1/2` to `[0, π]` and `0` to `[2π, 3π]`, and
  averages `cos (t + b)` to `0`.
* **One feature with frequency `0`.** The random kernel is `2 cos² b`, with mean `1`.
* **Not a function of `x - y`.** For one feature with frequency `1` and phase `0` on `ℝ`, the random
  kernel is `2` at `(0, 0)` and `0` at `(π/2, π/2)`.
* **The phases are needed.** Without them, the mean of one feature is
  `∫ cos ⟪ω, x - y⟫ dΛ + ∫ cos ⟪ω, x + y⟫ dΛ`.
* **The Gaussian kernel.** For frequencies with the centred Gaussian law of covariance `2γ I`, the
  mean is `exp (-γ ‖x - y‖²)`, and `σ² = 2dγ`.
* **The bounds on `ℝᵈ`**, for `D` features indexed by `Fin D` and a compact set.
-/

public section

open Metric MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti.Examples.RandomFourier

/-- The law of the phases is normalized Lebesgue measure on the closed interval `[0, 2π]`. -/
example : uniformMeasure 0 (2 * π) =
    (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Icc 0 (2 * π)) := by
  rw [uniformMeasure_eq_smul, sub_zero, restrict_Ioc_eq_restrict_Icc]

/-- The law of the phases is a probability measure. -/
example : IsProbabilityMeasure (uniformMeasure 0 (2 * π)) :=
  isProbabilityMeasure_uniformMeasure two_pi_pos

/-- The phases average `cos (t + b)` to `0`. -/
example (t : ℝ) : ∫ b, cos (t + b) ∂uniformMeasure 0 (2 * π) = 0 := by
  simpa using integral_cos_add_intCast_mul_uniformMeasure t one_ne_zero

/-- Half of the phases lie in `[0, π]`. -/
example : (uniformMeasure 0 (2 * π)).real (Icc 0 π) = 1 / 2 := by
  have h : Icc 0 π ∩ Ioc 0 (2 * π) = Ioc 0 π := by
    ext b
    simp only [mem_inter_iff, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨-, h₁⟩, h₂, -⟩
      exact ⟨h₂, h₁⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨h₁.le, h₂⟩, h₁, by linarith [pi_pos]⟩
  rw [measureReal_def, uniformMeasure_apply, h, volume_Ioc, sub_zero, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal two_pi_pos.le,
    ENNReal.toReal_ofReal pi_pos.le]
  field_simp

/-- The phases have no mass on `[2π, 3π]`. -/
example : uniformMeasure 0 (2 * π) (Icc (2 * π) (3 * π)) = 0 := by
  have h : Icc (2 * π) (3 * π) ∩ Ioc 0 (2 * π) ⊆ {2 * π} := fun b hb ↦
    le_antisymm hb.2.2 hb.1.1
  rw [uniformMeasure_apply, measure_mono_null h (measure_singleton _), mul_zero]

/-- One feature with frequency `0`. -/
example (b x y : ℝ) : rffKernel (fun _ : Fin 1 ↦ ((0 : ℝ), b)) x y = 2 * cos b ^ 2 := by
  simp [rffKernel_def, sq, mul_assoc]

/-- The mean of one feature with frequency `0` is `1`. -/
example (x y : ℝ) : ∫ s, rffKernel s x y ∂(Measure.pi fun _ : Fin 1 ↦
    (Measure.dirac (0 : ℝ)).prod (uniformMeasure 0 (2 * π))) = 1 := by
  simp [integral_rffKernel]

/-- The random kernel is not a function of `x - y`: it is `2` at `(0, 0)`. -/
example : rffKernel (fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ))) 0 0 = 2 := by
  simp [rffKernel_def]

/-- The random kernel is not a function of `x - y`: it is `0` at `(π / 2, π / 2)`. -/
example : rffKernel (fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ))) (π / 2) (π / 2) = 0 := by
  simp [rffKernel_def]

/-- Without phases, the mean has a second term, which is a function of `x + y`. -/
example (Λ : Measure ℝ) [IsProbabilityMeasure Λ] (x y : ℝ) :
    ∫ ω, rffKernel (fun _ : Fin 1 ↦ (ω, (0 : ℝ))) x y ∂Λ =
      ∫ ω, cos ⟪ω, x - y⟫ ∂Λ + ∫ ω, cos ⟪ω, x + y⟫ ∂Λ := by
  have hi (u : ℝ) : Integrable (fun ω : ℝ ↦ cos ⟪ω, u⟫) Λ :=
    .of_bound (by fun_prop) 1 (.of_forall fun ω ↦ abs_cos_le_one _)
  rw [← integral_add (hi _) (hi _)]
  simp [rffKernel_def, two_mul_cos_mul_cos, sub_mul, add_mul]

variable {d : ℕ}

/-- Random Fourier features for the Gaussian kernel `exp (-γ ‖x - y‖²)`: the frequencies have the
centred Gaussian law of covariance `2γ I`. -/
example {D : ℕ} [NeZero D] {γ : ℝ} (hγ : 0 ≤ γ) (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ s, rffKernel s x y ∂(Measure.pi fun _ : Fin D ↦
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (√(2 * γ) • ·)).prod
        (uniformMeasure 0 (2 * π))) = exp (-(γ * ‖x - y‖ ^ 2)) := by
  have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (√(2 * γ) • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [integral_rffKernel, integral_cos_inner_eq_re_charFun, charFun_map_smul,
    charFun_stdGaussian_sqrt_smul hγ, ← Complex.ofReal_neg, Complex.exp_ofReal_re]

/-- The second moment of the frequencies for the Gaussian kernel is `2dγ`. -/
example {γ : ℝ} (hγ : 0 ≤ γ) : ∫ ω, ‖ω‖ ^ 2
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).map (√(2 * γ) • ·) = 2 * d * γ := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt (mul_nonneg zero_le_two hγ)]
  rw [integral_const_mul, integral_norm_sq_stdGaussian, finrank_euclideanSpace_fin]
  ring

/-- The two bounds on `ℝᵈ`, for a kernel `k` with spectral measure `Λ`. -/
example {D : ℕ} (Λ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Λ]
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hk : ∀ x y, k x y = ∫ ω, cos ⟪ω, x - y⟫ ∂Λ) :
    (∀ x y, ∀ ε > 0, (Measure.pi fun _ : Fin D ↦ Λ.prod (uniformMeasure 0 (2 * π))).real
      {s | ε ≤ |rffKernel s x y - k x y|} ≤ 2 * exp (-(D * ε ^ 2) / 8)) ∧
    ∀ M : Set (EuclideanSpace ℝ (Fin d)), ∀ ε > 0,
      ε ≤ √(∫ ω, ‖ω‖ ^ 2 ∂Λ) * diam M →
      (Measure.pi fun _ : Fin D ↦ Λ.prod (uniformMeasure 0 (2 * π))).real
        {s | ∃ x ∈ M, ∃ y ∈ M, ε ≤ |rffKernel s x y - k x y|} ≤
        98 * (√(∫ ω, ‖ω‖ ^ 2 ∂Λ) * diam M / ε) ^ 2 * exp (-(D * ε ^ 2) / (32 * (d + 1))) := by
  simp only [hk]
  refine ⟨fun x y ε hε ↦ ?_, fun M ε hε hεM ↦ ?_⟩
  · simpa using measureReal_le_abs_rffKernel_sub_le (ι := Fin D) (Λ := Λ) x y hε.le
  · simpa using measureReal_exists_le_abs_rffKernel_sub_le (ι := Fin D) hε hεM

end TauCeti.Examples.RandomFourier
