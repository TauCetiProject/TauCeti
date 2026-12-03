/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.PenalizedLeastSquares

/-!
# The least-squares objective

The excess of the squared residual over its optimal value measures the distance of the
fitted value from the projection of the data onto the range. For a bounded operator on
real Hilbert spaces the gradient is the adjoint applied to the residual.

For finitely many vectors `φᵢ` of a real inner product space, targets `vᵢ` and weights
`c, λ ≥ 0`, a stationary point `λ f = c ∑ᵢ (vᵢ - ⟪f, φᵢ⟫) φᵢ` of the ridge objective
`c ∑ᵢ (vᵢ - ⟪f, φᵢ⟫)² + λ ‖f‖²` is a global minimizer
(`Finset.isMinOn_mul_sum_sub_inner_sq_add_mul_norm_sq`). With `c = n⁻¹` this is the normal
equation of kernel ridge regression.
-/

public section

open InnerProductSpace
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F]

/-- For a projectable range, the least-squares gap is half the squared distance from the
fitted value to the projection of the data. -/
theorem LinearMap.leastSquares_sub_iInf {𝕜 M : Type*} [RCLike 𝕜]
    [AddCommMonoid M] [Module 𝕜 M] [InnerProductSpace 𝕜 F]
    (A : M →ₗ[𝕜] F) [A.range.HasOrthogonalProjection] (b : F) (x : M) :
    ‖A x - b‖ ^ 2 / 2 - (⨅ y, ‖A y - b‖ ^ 2 / 2) =
      ‖A x - A.range.starProjection b‖ ^ 2 / 2 := by
  have split (z : M) : ‖A z - b‖ ^ 2 =
      ‖A z - A.range.starProjection b‖ ^ 2 + ‖A.rangeᗮ.starProjection b‖ ^ 2 := by
    have hp : A.range.starProjection (A z) = A z :=
      A.range.starProjection_eq_self_iff.mpr (A.mem_range_self z)
    have hq : A.rangeᗮ.starProjection (A z) = 0 := by simp [hp]
    simpa only [map_sub, hp, hq, zero_sub, norm_neg] using
      A.range.norm_sq_eq_add_norm_sq_starProjection (A z - b)
  obtain ⟨z, hz⟩ := A.range.starProjection_apply_mem b
  have infimum : (⨅ y, ‖A y - b‖ ^ 2 / 2) = ‖A.rangeᗮ.starProjection b‖ ^ 2 / 2 := by
    refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun y ↦ ?_) fun r hr ↦ ⟨z, ?_⟩
    · rw [split]
      linarith [sq_nonneg ‖A y - A.range.starProjection b‖]
    · rw [split, hz]
      simpa using hr
  rw [infimum, split]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The least-squares gradient is the adjoint applied to the residual. -/
theorem ContinuousLinearMap.hasGradientAt_leastSquares (A : E →L[ℝ] F) (b : F) (x : E) :
    HasGradientAt (fun y ↦ ‖A y - b‖ ^ 2 / 2) (A.adjoint (A x - b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simp_rw [div_eq_mul_inv]
  refine (((A.hasFDerivAt.sub_const b).norm_sq).mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply, toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, smul_eq_mul]

namespace Finset

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The first-order condition of ridge regression.** For vectors `φ i` indexed by a finite set
`s`, targets `v i` and weights `c, λ ≥ 0`, a vector `f` with `λ f = c ∑_{i ∈ s} (vᵢ - ⟪f, φᵢ⟫) φᵢ`
minimizes the ridge objective `f' ↦ c ∑_{i ∈ s} (vᵢ - ⟪f', φᵢ⟫)² + λ ‖f'‖²` over the whole
space. -/
theorem isMinOn_mul_sum_sub_inner_sq_add_mul_norm_sq (s : Finset ι) (φ : ι → H) (v : ι → ℝ)
    {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam) {f : H}
    (hf : lam • f = c • ∑ i ∈ s, (v i - ⟪f, φ i⟫_ℝ) • φ i) :
    IsMinOn (fun f' : H ↦ c * ∑ i ∈ s, (v i - ⟪f', φ i⟫_ℝ) ^ 2 + lam * ‖f'‖ ^ 2) Set.univ f := by
  let A : H →ₗ[ℝ] EuclideanSpace ℝ s :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun i ↦ ⟪z, φ i⟫_ℝ)
      map_add' := by intros; ext; simp [inner_add_left]
      map_smul' := by intros; ext; simp [real_inner_smul_left] }
  let y : EuclideanSpace ℝ s := WithLp.toLp 2 (fun i ↦ v i)
  have hmin : IsMinOn (fun z ↦ (2 * c) * ‖y - A z‖ ^ 2 / 2 + lam * ‖z‖ ^ 2)
      Set.univ f := by
    apply TauCeti.isMinOn_of_forall_mul_inner_le (by positivity)
    intro b
    -- Pair the first-order condition with the displacement.
    have hcross : c * ∑ i ∈ s, (v i - ⟪f, φ i⟫_ℝ) * ⟪b - f, φ i⟫_ℝ =
        lam * ⟪f, b - f⟫_ℝ := by
      have := congrArg (fun g ↦ ⟪g, b - f⟫_ℝ) hf
      simp only [real_inner_smul_left, sum_inner] at this
      rw [this]
      exact congrArg _ (sum_congr rfl fun i _ ↦ by rw [real_inner_comm (φ i) (b - f)])
    have hpair : (2 * c) * ⟪y - A f, A (b - f)⟫_ℝ = 2 * lam * ⟪f, b - f⟫_ℝ := by
      simp [PiLp.inner_apply, A, y, mul_comm,
        sum_attach s (fun i ↦ (v i - ⟪f, φ i⟫_ℝ) * ⟪b - f, φ i⟫_ℝ)]
      linear_combination 2 * hcross
    rw [hpair, inner_sub_right, real_inner_self_eq_norm_sq]
    have hnorm := norm_sub_sq_real b f
    rw [real_inner_comm f b] at hnorm
    nlinarith [mul_nonneg hlam (sq_nonneg ‖b - f‖)]
  have hobj (z : H) : (2 * c) * ‖y - A z‖ ^ 2 / 2 =
      c * ∑ i ∈ s, (v i - ⟪z, φ i⟫_ℝ) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, A, y,
      sum_attach s (fun i ↦ (v i - ⟪z, φ i⟫_ℝ) ^ 2)]
    ring
  simpa only [hobj] using hmin

end Finset
