/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic

/-!
# Saturation of Tikhonov regularization with noisy data

A single singular pair at `s > 0` gives a perturbation of norm `s³` for which **every**
nonnegative parameter incurs an error of at least a fixed multiple of `s²`. The sign of
the perturbation prevents the noise from cancelling the bias in that singular direction.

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
  {K : X →L[𝕜] Y}

/-- Testing the perturbed normal equation in the singular direction detects the noise. -/
private theorem noise_le_of_normal_eq {s : ℝ} {e : X} {g : Y}
    (he : ‖e‖ = 1) (hKe : K e = (s : 𝕜) • g) (hKg : adjoint K g = (s : 𝕜) • e)
    {x w : X} {α d : ℝ} (hα : 0 ≤ α) (hd : |d| = 1)
    (hx : d * RCLike.re ⟪e, x⟫_𝕜 ≤ 0)
    (hw : (α : 𝕜) • w + adjoint K (K w) =
      ((d * s ^ 4 : ℝ) : 𝕜) • e - (α : 𝕜) • x) :
    s ^ 4 ≤ (α + s ^ 2) * ‖w‖ := by
  have heq := congrArg (fun z ↦ RCLike.re ⟪e, z⟫_𝕜) hw
  have hgw : ⟪g, K w⟫_𝕜 = (s : 𝕜) * ⟪e, w⟫_𝕜 := by
    rw [← adjoint_inner_left, hKg, inner_smul_left, RCLike.conj_ofReal]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, adjoint_inner_right, hKe,
    inner_smul_left, RCLike.conj_ofReal, hgw, inner_self_eq_norm_sq_to_K, he, RCLike.ofReal_one,
    one_pow, mul_one, map_add, map_sub, RCLike.re_ofReal_mul, RCLike.ofReal_re] at heq
  have hle : d * RCLike.re ⟪e, w⟫_𝕜 ≤ ‖w‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul, hd, one_mul]
    exact (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
      (by rw [he, one_mul]))
  have hd2 : d ^ 2 = 1 := by rw [← sq_abs, hd, one_pow]
  calc
    s ^ 4 ≤ d ^ 2 * s ^ 4 - α * (d * RCLike.re ⟪e, x⟫_𝕜) := by
      rw [hd2, one_mul]
      linarith only [mul_nonpos_of_nonneg_of_nonpos hα hx]
    _ = (α + s ^ 2) * (d * RCLike.re ⟪e, w⟫_𝕜) := by
      linear_combination -d * heq
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

/-- A single singular pair at `s > 0` gives a datum at distance `s³` from `K x` with error
at least a fixed multiple of `s²` for every nonnegative parameter. Only `e` needs normalization:
the two singular relations then give `‖g‖ = 1`. -/
theorem _root_.ContinuousLinearMap.exists_norm_sub_eq_and_le_tikhonov_error
    (K : X →L[𝕜] Y) {s : ℝ} {e : X} {g : Y} (hs : 0 < s) (he : ‖e‖ = 1)
    (hKe : K e = (s : 𝕜) • g) (hKg : adjoint K g = (s : 𝕜) • e) (x : X) :
    ∃ y : Y, ‖y - K x‖ = s ^ 3 ∧ ∀ α : ℝ, 0 ≤ α →
      s ^ 2 * ‖x‖ ≤ (2 * ‖K‖ ^ 2 + ‖x‖) * ‖tikhonov K α y - x‖ := by
  have hg : ‖g‖ = 1 :=
    (norm_eq_of_apply_eq_smul_of_adjoint_apply_eq (RCLike.ofReal_ne_zero.2 hs.ne') hKe hKg).trans he
  have hK : s ≤ ‖K‖ := by
    simpa only [hKe, norm_smul, RCLike.norm_ofReal, abs_of_pos hs, he, hg, mul_one]
      using K.le_opNorm e
  have hsK := pow_le_pow_left₀ hs.le hK 2
  obtain ⟨d, hd, hx⟩ : ∃ d : ℝ, |d| = 1 ∧ d * RCLike.re ⟪e, x⟫_𝕜 ≤ 0 := by
    rcases le_total (RCLike.re ⟪e, x⟫_𝕜) 0 with h₁ | h₁
    · exact ⟨1, abs_one, by simpa using h₁⟩
    · exact ⟨-1, by simp, by simpa using h₁⟩
  let y := K x + ((d * s ^ 3 : ℝ) : 𝕜) • g
  refine ⟨y, ?_, fun α hα ↦ ?_⟩
  · simp only [y, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, abs_mul,
      hd, abs_of_pos (pow_pos hs 3), hg, one_mul, mul_one]
  by_cases hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)
  swap
  · simp only [tikhonov_def, Ring.inverse_non_unit _ hA, zero_comp, zero_apply, zero_sub, norm_neg]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg x, sq_nonneg ‖K‖]) (norm_nonneg _)
  set w := tikhonov K α y - x
  have hw : (α : 𝕜) • w + adjoint K (K w) =
      ((d * s ^ 4 : ℝ) : 𝕜) • e - (α : 𝕜) • x := by
    have hpow : ((d * s ^ 3 : ℝ) : 𝕜) * (s : 𝕜) = ((d * s ^ 4 : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, mul_assoc, ← pow_succ]
    dsimp only [w, y]
    simp only [smul_sub, map_sub]
    rw [sub_add_sub_comm, smul_tikhonov_add_adjoint_apply K hA]
    simp only [map_add, map_smul, hKg, smul_smul, hpow]
    abel
  have hn := noise_le_of_normal_eq he hKe hKg hα hd hx hw
  have hb := K.bias_le_of_normal_eq hw
  simp only [norm_smul, RCLike.norm_ofReal, abs_mul, hd, abs_of_pos (pow_pos hs 4),
    he, one_mul, mul_one] at hb
  -- Weight the bias bound by s² and use the noise bound to eliminate the parameter.
  apply le_of_mul_le_mul_left _ (show 0 < α + s ^ 2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hn hb) (sq_nonneg s),
    mul_le_mul_of_nonneg_right hn (norm_nonneg x),
    mul_le_mul_of_nonneg_right hsK (show 0 ≤ (2 * α + s ^ 2) * ‖w‖ by positivity)]

/-- Noisy saturation for an operator with arbitrarily small positive singular values.
The parameter may depend on the datum and the noise radius. -/
theorem eq_zero_of_isLittleO_tikhonov_noisy_of_exists_singular (K : X →L[𝕜] Y)
    (hK : ∀ s > 0, ∃ (σ : ℝ) (e : X) (g : Y), 0 < σ ∧ σ < s ∧ ‖e‖ = 1 ∧
      K e = (σ : 𝕜) • g ∧ adjoint K g = (σ : 𝕜) • e)
    (x : X) (E : ℝ → ℝ)
    (hE : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : Y, ‖y - K x‖ = δ →
      ∃ α : ℝ, 0 ≤ α ∧ ‖tikhonov K α y - x‖ ≤ E δ)
    (ho : E =o[𝓝[>] 0] fun δ ↦ δ ^ (2 / 3 : ℝ)) : x = 0 := by
  by_contra hx
  have hx' := norm_pos_iff.mpr hx
  let C := 2 * ‖K‖ ^ 2 + ‖x‖
  have hC : 0 < C := by unfold C; positivity
  have hε : 0 < ‖x‖ / (2 * C) := div_pos hx' (by positivity)
  obtain ⟨b, hb, hbound⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (hE.and (ho.def hε))
  obtain ⟨σ, e, g, hs, hσ, he₁, hKe, hKg⟩ := hK (min 1 b) (lt_min one_pos hb)
  have hδ : σ ^ 3 < b :=
    (pow_le_of_le_one hs.le (lt_min_iff.mp hσ).1.le three_ne_zero).trans_lt (lt_min_iff.mp hσ).2
  obtain ⟨hi, he⟩ := hbound ⟨pow_pos hs 3, hδ⟩
  obtain ⟨y, hy, hlow⟩ := K.exists_norm_sub_eq_and_le_tikhonov_error hs he₁ hKe hKg x
  obtain ⟨α, hα, hu⟩ := hi y hy
  have hp : (σ ^ 3) ^ (2 / 3 : ℝ) = σ ^ 2 := by
    rw [← Real.rpow_natCast_mul hs.le]
    norm_num
  rw [hp, Real.norm_of_nonneg (sq_nonneg _)] at he
  apply (lt_irrefl (σ ^ 2 * ‖x‖))
  calc
    σ ^ 2 * ‖x‖ ≤ C * ‖tikhonov K α y - x‖ := hlow α hα
    _ ≤ C * (‖x‖ / (2 * C) * σ ^ 2) :=
      mul_le_mul_of_nonneg_left (hu.trans ((le_abs_self _).trans he)) hC.le
    _ = σ ^ 2 * ‖x‖ / 2 := by field_simp
    _ < _ := half_lt_self (by positivity)

/-- **Noisy saturation for Tikhonov regularization.** For a compact operator of infinite
rank, a uniform error of order `o(δ^(2/3))` forces the solution to vanish. It suffices to
attain the bound on the spheres of all sufficiently small radii, with a nonnegative
parameter that may depend on both the radius and the observed datum. -/
theorem _root_.IsCompactOperator.eq_zero_of_isLittleO_tikhonov_noisy (hK : IsCompactOperator K)
    (hinf : ¬ FiniteDimensional 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y))) (x : X) (E : ℝ → ℝ)
    (hE : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : Y, ‖y - K x‖ = δ →
      ∃ α : ℝ, 0 ≤ α ∧ ‖tikhonov K α y - x‖ ≤ E δ)
    (ho : E =o[𝓝[>] 0] fun δ ↦ δ ^ (2 / 3 : ℝ)) : x = 0 := by
  obtain ⟨s, σ, g, _, h, ht⟩ := hK.exists_isSingularSystem
  have : Infinite s :=
    not_finite_iff_infinite.mp (fun hf ↦ hinf (h.finiteDimensional_range_iff.mpr hf))
  refine eq_zero_of_isLittleO_tikhonov_noisy_of_exists_singular K (fun b hb ↦ ?_) x E hE ho
  obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds hb)).exists
  exact ⟨σ i, i, g i, h.pos i, hi, h.orthonormal_e.1 i, h.apply_e i, h.adjoint_apply_g i⟩

end TauCeti
