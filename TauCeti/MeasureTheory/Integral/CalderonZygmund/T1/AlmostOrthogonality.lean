/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Almost orthogonality for standard kernels: far pairs

This file bounds a standard kernel `K` tested against a function `φ` of integral zero. Let `K` have
values in a normed ring, growth exponent `n`, constant `C` and smoothness exponent `δ`, on a
pseudometric space with a measure. Let `φ` be integrable, vanish almost everywhere off
`closedBall y s`, and satisfy `∫ φ = 0`.

* `TauCeti.IsStandardKernel.norm_integral_smul_le_of_lt_dist`: if `2 * s < dist u y`, then
  `‖∫ v, K u v • φ v‖ ≤ C * s ^ δ / dist u y ^ (n + δ) * ‖φ‖₁`, where `φ` has values in a real
  normed space on which the ring acts boundedly.
* `TauCeti.IsStandardKernel.norm_integral_smul_left_le_of_lt_dist`: the same bound for
  `∫ v, K v u • φ v`.
* `TauCeti.IsStandardKernel.norm_integral_integral_mul_mul_le`: if `0 ≤ n + δ` and `2 * s < d`, if
  `K`, `φ` and `ψ` have values in a normed real algebra, and if `ψ` is integrable and vanishes
  almost everywhere on the points `u` with `dist u y < d`, then
  `‖∫ u, ∫ v, K u v * φ v * ψ u‖ ≤ C * s ^ δ / d ^ (n + δ) * ‖φ‖₁ * ‖ψ‖₁`.
* `TauCeti.IsStandardKernel.norm_integral_integral_mul_mul_left_le`: the same bound for
  `∫ u, ∫ v, K v u * φ v * ψ u`, where `φ` is integrated against the first variable of `K`.

Since `∫ φ = 0`, the kernel `K u v` may be replaced by `K u v - K u y`, and the smoothness of `K`
gives the factor `s ^ δ`. If `ψ` lives at the scale `r ≥ s`, this is the gain `(s / r) ^ δ` in the
ratio of the scales, relative to `r ^ δ`, from which the almost-orthogonality estimates in the proof
of the `T(1)` theorem start.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
-/

public section

open MeasureTheory Metric
open scoped NNReal

namespace TauCeti.IsStandardKernel

variable {X 𝕜 E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
  [NormedRing 𝕜] {K : X → X → 𝕜} {n δ s : ℝ} {C : ℝ≥0} {y : X}

section SMul

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {u : X} {φ : X → E}

/-- **Decay against a function of integral zero.** Let `K` be a standard kernel with values in a
normed ring. Let `φ` have values in a real normed space on which the ring acts boundedly, be
integrable, vanish almost everywhere off `closedBall y s`, and have integral zero. Then, for
`2 * s < dist u y`, `‖∫ v, K u v • φ v‖ ≤ C * s ^ δ / dist u y ^ (n + δ) * ∫ v, ‖φ v‖`. -/
theorem norm_integral_smul_le_of_lt_dist (h : IsStandardKernel K n C δ) (hu : 2 * s < dist u y)
    (hφ : Integrable φ μ) (hsupp : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0)
    (hmean : ∫ v, φ v ∂μ = 0) :
    ‖∫ v, K u v • φ v ∂μ‖ ≤ C * s ^ δ / dist u y ^ (n + δ) * ∫ v, ‖φ v‖ ∂μ := by
  have hle : ∀ᵐ v ∂μ, ‖K u v • φ v - K u y • φ v‖ ≤
      C * s ^ δ / dist u y ^ (n + δ) * ‖φ v‖ := by
    filter_upwards [hsupp] with v hv
    by_cases hvy : v ∈ closedBall y s
    · rw [mem_closedBall] at hvy
      have hδ := h.exponent_pos.le
      have hK := (h.norm_sub_le_mul_rpow (x := u) (y := v) (y' := y) (by linarith)).1
      rw [Real.rpow_neg dist_nonneg, ← mul_assoc, ← div_eq_mul_inv] at hK
      rw [← sub_smul]
      refine (norm_smul_le _ _).trans ?_
      gcongr
      exact hK.trans (by gcongr)
    · simp [hv hvy]
  rw [← integral_const_mul]
  -- A bounded additive action on a real normed space is automatically real linear.
  have := ContinuousConstSMul.smulCommClass_real 𝕜 E
  have := SMulCommClass.symm 𝕜 ℝ E
  have hzero : ∫ v, K u y • φ v ∂μ = 0 := by rw [hφ.integral_smul, hmean, smul_zero]
  rw [← integral_sub_eq_left_of_integral_eq_zero (fun v ↦ K u v • φ v) (hφ.fun_smul (K u y)) hzero]
  exact norm_integral_le_of_norm_le (hφ.norm.const_mul _) hle

/-- First-variable counterpart of `norm_integral_smul_le_of_lt_dist`: under the same hypotheses,
`‖∫ v, K v u • φ v‖ ≤ C * s ^ δ / dist u y ^ (n + δ) * ∫ v, ‖φ v‖`. -/
theorem norm_integral_smul_left_le_of_lt_dist (h : IsStandardKernel K n C δ)
    (hu : 2 * s < dist u y) (hφ : Integrable φ μ)
    (hsupp : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0) (hmean : ∫ v, φ v ∂μ = 0) :
    ‖∫ v, K v u • φ v ∂μ‖ ≤ C * s ^ δ / dist u y ^ (n + δ) * ∫ v, ‖φ v‖ ∂μ :=
  h.swap.norm_integral_smul_le_of_lt_dist hu hφ hsupp hmean

end SMul

variable [NormedAlgebra ℝ 𝕜] {φ ψ : X → 𝕜} {d : ℝ}

/-- **Almost orthogonality of far pairs.** Let `K` be a standard kernel with values in a normed real
algebra, and let `0 ≤ n + δ` and `2 * s < d`. Let `φ` and `ψ` have values in the same algebra and be
integrable, let `φ` vanish almost everywhere off `closedBall y s` and have integral zero, and let
`ψ` vanish at almost every `u` with `dist u y < d`. Then `‖∫ u, ∫ v, K u v * φ v * ψ u‖` is at most
`C * s ^ δ / d ^ (n + δ) * (∫ v, ‖φ v‖) * ∫ u, ‖ψ u‖`. -/
theorem norm_integral_integral_mul_mul_le (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ)
    (hsd : 2 * s < d) (hφ : Integrable φ μ) (hφs : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0)
    (hmean : ∫ v, φ v ∂μ = 0) (hψ : Integrable ψ ν) (hψs : ∀ᵐ u ∂ν, dist u y < d → ψ u = 0) :
    ‖∫ u, ∫ v, K u v * φ v * ψ u ∂μ ∂ν‖ ≤
      C * s ^ δ / d ^ (n + δ) * (∫ v, ‖φ v‖ ∂μ) * ∫ u, ‖ψ u‖ ∂ν := by
  obtain hs | hs := lt_or_ge s 0
  · -- The ball `closedBall y s` is empty, so `φ` vanishes almost everywhere.
    have hφ0 : ∀ᵐ v ∂μ, φ v = 0 := hφs.mono fun v hv ↦ hv (by simp [closedBall_eq_empty.2 hs])
    have hK0 (u : X) : ∫ v, K u v * φ v * ψ u ∂μ = 0 :=
      integral_eq_zero_of_ae (hφ0.mono fun v hv ↦ by simp [hv])
    simp only [hK0, integral_zero, norm_zero]
    rw [integral_eq_zero_of_ae (hφ0.mono fun v hv ↦ by simp [hv]), mul_zero, zero_mul]
  have hd : 0 < d := by linarith
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hψ.norm.const_mul _) ?_
  filter_upwards [hψs] with u hu
  obtain hud | hud := lt_or_ge (dist u y) d
  · simp [hu hud]
  -- `v ↦ φ v * ψ u` is integrable, vanishes where `φ` does, and has integral zero.
  have hmean' : ∫ v, φ v * ψ u ∂μ = 0 := by
    rw [integral_mul_const_of_integrable hφ, hmean, zero_mul]
  have hle := h.norm_integral_smul_le_of_lt_dist (hsd.trans_le hud) (hφ.mul_const (ψ u))
    (hφs.mono fun v hv hvy ↦ by rw [hv hvy, zero_mul]) hmean'
  simp only [smul_eq_mul, ← mul_assoc] at hle
  have hnorm : ∫ v, ‖φ v * ψ u‖ ∂μ ≤ (∫ v, ‖φ v‖ ∂μ) * ‖ψ u‖ := by
    rw [← integral_mul_const]
    exact integral_mono (hφ.mul_const _).norm (hφ.norm.mul_const _) fun v ↦ norm_mul_le _ _
  calc ‖∫ v, K u v * φ v * ψ u ∂μ‖
      ≤ C * s ^ δ / dist u y ^ (n + δ) * ∫ v, ‖φ v * ψ u‖ ∂μ := hle
    _ ≤ C * s ^ δ / d ^ (n + δ) * ((∫ v, ‖φ v‖ ∂μ) * ‖ψ u‖) := by gcongr
    _ = C * s ^ δ / d ^ (n + δ) * (∫ v, ‖φ v‖ ∂μ) * ‖ψ u‖ := (mul_assoc _ _ _).symm

/-- First-variable counterpart of `norm_integral_integral_mul_mul_le`: under the same hypotheses,
`‖∫ u, ∫ v, K v u * φ v * ψ u‖ ≤ C * s ^ δ / d ^ (n + δ) * (∫ v, ‖φ v‖) * ∫ u, ‖ψ u‖`. The function
`φ` of integral zero is integrated first, against the first variable of `K`. -/
theorem norm_integral_integral_mul_mul_left_le (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ)
    (hsd : 2 * s < d) (hφ : Integrable φ μ) (hφs : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0)
    (hmean : ∫ v, φ v ∂μ = 0) (hψ : Integrable ψ ν) (hψs : ∀ᵐ u ∂ν, dist u y < d → ψ u = 0) :
    ‖∫ u, ∫ v, K v u * φ v * ψ u ∂μ ∂ν‖ ≤
      C * s ^ δ / d ^ (n + δ) * (∫ v, ‖φ v‖ ∂μ) * ∫ u, ‖ψ u‖ ∂ν :=
  h.swap.norm_integral_integral_mul_mul_le hn hsd hφ hφs hmean hψ hψs

end TauCeti.IsStandardKernel
