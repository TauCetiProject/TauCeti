/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Saturation of Tikhonov regularization with noisy data

A singular value `s` gives a perturbation of norm `s³` for which **every** nonnegative
parameter incurs an error of at least a fixed multiple of `s²`. The sign of the
perturbation prevents the noise from cancelling the bias in that singular direction.

For a compact operator of infinite rank, these radii accumulate at zero. Thus even a
parameter chosen separately for each datum cannot achieve a uniform error of order
`o(δ^(2/3))` on the noise spheres unless the solution vanishes.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer,
  1996, Proposition 5.3 and (5.20), p. 120.
-/

public section

open ContinuousLinearMap Filter Topology Asymptotics
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
  {K : X →L[𝕜] Y} {ι : Type*} {σ : ι → ℝ} {e : ι → X} {g : ι → Y}

/-- Testing the perturbed normal equation in the singular direction detects the noise. -/
private theorem noise_le_of_normal_eq (h : IsSingularSystem K σ e g) (i : ι)
    {x w : X} {α d : ℝ} (hα : 0 ≤ α) (hd : |d| = 1)
    (hx : d * RCLike.re ⟪e i, x⟫_𝕜 ≤ 0)
    (hw : (α : 𝕜) • w + adjoint K (K w) =
      ((d * σ i ^ 4 : ℝ) : 𝕜) • e i - (α : 𝕜) • x) :
    σ i ^ 4 ≤ (α + σ i ^ 2) * ‖w‖ := by
  have heq := congrArg (fun z ↦ RCLike.re ⟪e i, z⟫_𝕜) hw
  simp only [inner_add_right, inner_sub_right, inner_smul_right, h.inner_e_adjoint_apply,
    h.inner_g_apply, inner_self_eq_norm_sq_to_K, h.orthonormal_e.1 i, RCLike.ofReal_one,
    one_pow, mul_one, map_add, map_sub, RCLike.re_ofReal_mul, RCLike.ofReal_re] at heq
  have hle : d * RCLike.re ⟪e i, w⟫_𝕜 ≤ ‖w‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul, hd, one_mul]
    exact (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
      (by rw [h.orthonormal_e.1 i, one_mul]))
  have hd2 : d ^ 2 = 1 := by rw [← sq_abs, hd, one_pow]
  calc
    σ i ^ 4 ≤ d ^ 2 * σ i ^ 4 - α * (d * RCLike.re ⟪e i, x⟫_𝕜) := by
      rw [hd2, one_mul]
      linarith only [mul_nonpos_of_nonneg_of_nonpos hα hx]
    _ = (α + σ i ^ 2) * (d * RCLike.re ⟪e i, w⟫_𝕜) := by
      linear_combination -d * heq
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

/-- A norm estimate on the same equation detects the regularization bias. -/
private theorem bias_le_of_normal_eq {u x w : X} {α : ℝ}
    (hw : (α : 𝕜) • w + adjoint K (K w) = u - (α : 𝕜) • x) :
    α * ‖x‖ ≤ ‖u‖ + (α + ‖K‖ ^ 2) * ‖w‖ := by
  have h₁ : ‖adjoint K (K w)‖ ≤ ‖K‖ ^ 2 * ‖w‖ :=
    ((adjoint K ∘L K).le_opNorm w).trans_eq (by rw [norm_adjoint_comp_self, sq])
  have hu : (α : 𝕜) • (x + w) = u - adjoint K (K w) := by
    rw [smul_add, eq_sub_iff_add_eq, add_assoc, hw, add_sub_cancel]
  have h₂ := norm_sub_le u (adjoint K (K w))
  rw [← hu, norm_smul, RCLike.norm_ofReal] at h₂
  have h₃ := abs_norm_sub_norm_le x (-w)
  rw [norm_neg, sub_neg_eq_add] at h₃
  have h₄ : α * (‖x‖ - ‖w‖) ≤ |α| * ‖x + w‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
  linarith

/-- At noise level `σᵢ³`, one datum forces an error proportional to `σᵢ²` simultaneously
for all nonnegative parameters. This holds for a single singular system, even in finite
dimension. -/
theorem IsSingularSystem.exists_norm_sub_eq_and_le_tikhonov_error
    (h : IsSingularSystem K σ e g) (i : ι) (x : X) :
    ∃ y : Y, ‖y - K x‖ = σ i ^ 3 ∧ ∀ α : ℝ, 0 ≤ α →
      σ i ^ 2 * ‖x‖ ≤ (2 * ‖K‖ ^ 2 + ‖x‖) * ‖tikhonov K α y - x‖ := by
  have hs := h.pos i
  have hK := K.le_opNorm (e i)
  rw [h.apply_e, norm_smul, RCLike.norm_ofReal, abs_of_pos hs, h.orthonormal_e.1 i,
    h.orthonormal_g.1 i, mul_one, mul_one] at hK
  have hsK := pow_le_pow_left₀ hs.le hK 2
  obtain ⟨d, hd, hx⟩ : ∃ d : ℝ, |d| = 1 ∧ d * RCLike.re ⟪e i, x⟫_𝕜 ≤ 0 := by
    rcases le_total (RCLike.re ⟪e i, x⟫_𝕜) 0 with h₁ | h₁
    · exact ⟨1, abs_one, by simpa using h₁⟩
    · exact ⟨-1, by simp, by simpa using h₁⟩
  let y := K x + ((d * σ i ^ 3 : ℝ) : 𝕜) • g i
  refine ⟨y, ?_, fun α hα ↦ ?_⟩
  · rw [show y = K x + _ from rfl, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal,
      abs_mul, hd, abs_of_pos (pow_pos hs 3), h.orthonormal_g.1 i, one_mul, mul_one]
  by_cases hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)
  swap
  · simp only [tikhonov_def, Ring.inverse_non_unit _ hA, zero_comp, zero_apply, zero_sub, norm_neg]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg x, sq_nonneg ‖K‖]) (norm_nonneg _)
  set w := tikhonov K α y - x
  have hw : (α : 𝕜) • w + adjoint K (K w) =
      ((d * σ i ^ 4 : ℝ) : 𝕜) • e i - (α : 𝕜) • x := by
    have hpow : ((d * σ i ^ 3 : ℝ) : 𝕜) * (σ i : 𝕜) = ((d * σ i ^ 4 : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, mul_assoc, ← pow_succ]
    dsimp only [w]
    rw [smul_sub, map_sub, map_sub, sub_add_sub_comm, smul_tikhonov_add_adjoint_apply K hA,
      show y = K x + _ from rfl, map_add, map_smul, h.adjoint_apply_g, smul_smul, hpow]
    abel
  have hn := noise_le_of_normal_eq h i hα hd hx hw
  have hb := bias_le_of_normal_eq hw
  rw [norm_smul, RCLike.norm_ofReal, abs_mul, hd, abs_of_pos (pow_pos hs 4),
    h.orthonormal_e.1 i, one_mul, mul_one] at hb
  -- Weight the bias bound by σᵢ² and use the noise bound to eliminate the parameter.
  apply le_of_mul_le_mul_left _ (show 0 < α + σ i ^ 2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hn hb) (sq_nonneg (σ i)),
    mul_le_mul_of_nonneg_right hn (norm_nonneg x),
    mul_le_mul_of_nonneg_right hsK (show 0 ≤ (2 * α + σ i ^ 2) * ‖w‖ by positivity)]

/-- **Noisy saturation for Tikhonov regularization.** For a compact operator of infinite
rank, a uniform error of order `o(δ^(2/3))` forces the solution to vanish. It suffices to
attain the bound on the spheres of all sufficiently small radii, with a nonnegative
parameter that may depend on both the radius and the observed datum. -/
theorem eq_zero_of_isLittleO_tikhonov_noisy (hK : IsCompactOperator K)
    (hinf : ¬ FiniteDimensional 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y))) (x : X) (E : ℝ → ℝ)
    (hE : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : Y, ‖y - K x‖ = δ →
      ∃ α : ℝ, 0 ≤ α ∧ ‖tikhonov K α y - x‖ ≤ E δ)
    (ho : E =o[𝓝[>] 0] fun δ ↦ δ ^ (2 / 3 : ℝ)) : x = 0 := by
  by_contra hx
  have hx' := norm_pos_iff.mpr hx
  obtain ⟨s, σ, g, _, h, ht⟩ := hK.exists_isSingularSystem
  have : Infinite s :=
    not_finite_iff_infinite.mp (fun hf ↦ hinf (h.finiteDimensional_range_iff.mpr hf))
  have ht₃ : Tendsto (fun i ↦ σ i ^ 3) cofinite (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i ↦ pow_pos (h.pos i) 3⟩
    simpa using ht.pow 3
  let C := 2 * ‖K‖ ^ 2 + ‖x‖
  have hC : 0 < C := by unfold C; positivity
  have hε : 0 < ‖x‖ / (2 * C) := div_pos hx' (by positivity)
  obtain ⟨i, hi, he⟩ := (ht₃.eventually (hE.and (ho.def hε))).exists
  obtain ⟨y, hy, hlow⟩ := h.exists_norm_sub_eq_and_le_tikhonov_error i x
  obtain ⟨α, hα, hu⟩ := hi y hy
  have hp : (σ i ^ 3) ^ (2 / 3 : ℝ) = σ i ^ 2 := by
    rw [← Real.rpow_natCast_mul (h.pos i).le]
    norm_num
  rw [hp, Real.norm_of_nonneg (sq_nonneg _)] at he
  have hs := h.pos i
  apply (lt_irrefl (σ i ^ 2 * ‖x‖))
  calc
    σ i ^ 2 * ‖x‖ ≤ C * ‖tikhonov K α y - x‖ := hlow α hα
    _ ≤ C * (‖x‖ / (2 * C) * σ i ^ 2) :=
      mul_le_mul_of_nonneg_left (hu.trans ((le_abs_self _).trans he)) hC.le
    _ = σ i ^ 2 * ‖x‖ / 2 := by field_simp
    _ < _ := half_lt_self (by positivity)

end TauCeti
