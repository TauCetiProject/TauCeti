/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.InnerProductSpace.Lipschitz

/-!
# Operator norm bounds from symmetric quadratic forms

The real part of the quadratic form of a continuous linear map `T` is bounded in absolute value
by `‖T‖ * ‖x‖ ^ 2`. Conversely, the Rayleigh quotient identifies the operator norm of a symmetric
continuous linear map with the supremum of the absolute real part of its quadratic form on unit
vectors.

For an invertible operator `u` on a Hilbert space, the quadratic form of `1 - ‖u‖⁻² u* u` gives
`‖1 - ‖u‖⁻² u* u‖ < 1` (`ContinuousLinearMap.norm_one_sub_smul_star_mul_self_lt_one`), so
`‖u‖⁻² u* u` can be inverted by a Neumann series
(used in `LinearPMap.units_inv_mem_commutatorDomain`).
-/

public section

open Metric RCLike

namespace ContinuousLinearMap

/-- The absolute value of the real part of the quadratic form of a continuous linear map at `x`
is at most its operator norm times `‖x‖ ^ 2`. -/
theorem abs_re_inner_map_self_le_opNorm {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (T : E →L[𝕜] E) (x : E) :
    |RCLike.re (Inner.inner 𝕜 (T x) x)| ≤ ‖T‖ * ‖x‖ ^ 2 :=
  calc |RCLike.re (Inner.inner 𝕜 (T x) x)| ≤ ‖Inner.inner 𝕜 (T x) x‖ := abs_re_le_norm _
    _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := by gcongr; exact T.le_opNorm x
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

/-- A bound `‖T x‖² ≤ C * re ⟪T x, x⟫` with `C ≥ 0` bounds the operator norm by `C`.
No symmetry or completeness assumption is needed. -/
theorem norm_le_of_norm_sq_le_mul_re_inner {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (T : E →L[𝕜] E) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, ‖T x‖ ^ 2 ≤ C * RCLike.re (Inner.inner 𝕜 (T x) x)) :
    ‖T‖ ≤ C := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  apply T.opNorm_le_of_lipschitzWith (K := NNReal.mk C hC)
  apply TauCeti.lipschitzWith_of_norm_sub_sq_le_mul_inner_sub
  intro x y
  simpa only [map_sub, real_inner_eq_re_inner, NNReal.coe_mk] using h (x - y)

/-- For a symmetric continuous linear map, a nonnegative uniform bound on the absolute value of
the real part of its quadratic form over unit vectors bounds its operator norm. -/
theorem norm_le_of_forall_norm_eq_one_abs_re_inner_map_self_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (T : E →L[𝕜] E) (hT : T.IsSymmetric)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : E, ‖x‖ = 1 → |RCLike.re (Inner.inner 𝕜 (T x) x)| ≤ C) : ‖T‖ ≤ C := by
  rw [T.norm_eq_iSup_rayleighQuotient hT]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · subst x
    simpa only [rayleighQuotient_apply_zero, abs_zero] using hC
  · have hxmem : T.rayleighQuotient x ∈
        T.rayleighQuotient '' ({0}ᶜ : Set E) := ⟨x, hx, rfl⟩
    rw [T.image_rayleigh_eq_image_rayleigh_sphere (by norm_num : (0 : ℝ) < 1)] at hxmem
    obtain ⟨y, hy, hxy⟩ := hxmem
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hquotient : T.rayleighQuotient y =
        RCLike.re (Inner.inner 𝕜 (T y) y) := by
      simp [rayleighQuotient, reApplyInnerSelf_apply, hy_norm]
    rw [← hxy, hquotient]
    exact h y hy_norm

/-- For an invertible operator `u` on a Hilbert space, `c u* u` with `c = ‖u‖⁻²` is within
distance less than `1` of the identity: `‖1 - c u* u‖ < 1`. -/
theorem norm_one_sub_smul_star_mul_self_lt_one {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (u : (E →L[𝕜] E)ˣ) :
    ‖1 - (((‖(u : E →L[𝕜] E)‖ ^ 2)⁻¹ : ℝ) : 𝕜) • (star (u : E →L[𝕜] E) * u)‖ < 1 := by
  obtain _ | _ := subsingleton_or_nontrivial E
  · simp [Subsingleton.elim _ (0 : E →L[𝕜] E)]
  set U : E →L[𝕜] E := ↑u
  set V : E →L[𝕜] E := ↑u⁻¹
  set c : ℝ := (‖U‖ ^ 2)⁻¹
  have hU : 0 < ‖U‖ := norm_pos_iff.2 u.ne_zero
  have hV : 0 < ‖V‖ := norm_pos_iff.2 u⁻¹.ne_zero
  have hUV : 1 ≤ ‖U‖ * ‖V‖ := by
    simpa [V, U, mul_comm ‖U‖] using norm_mul_le (↑u⁻¹ : E →L[𝕜] E) U
  have hcV : c * (‖V‖ ^ 2)⁻¹ = ((‖U‖ * ‖V‖) ^ 2)⁻¹ := by rw [mul_pow, mul_inv]
  have hcV₀ : 0 < c * (‖V‖ ^ 2)⁻¹ := by positivity
  have hcV₁ : c * (‖V‖ ^ 2)⁻¹ ≤ 1 := hcV ▸ inv_le_one_of_one_le₀ (one_le_pow₀ hUV)
  have hX : IsSelfAdjoint (1 - (c : 𝕜) • (star U * U)) :=
    (IsSelfAdjoint.one _).sub (IsSelfAdjoint.smul (by
      rw [IsSelfAdjoint, ← starRingEnd_apply, RCLike.conj_ofReal]) (IsSelfAdjoint.star_mul_self U))
  refine (norm_le_of_forall_norm_eq_one_abs_re_inner_map_self_le _ hX.isSymmetric
    (sub_nonneg.2 hcV₁) fun x hx ↦ ?_).trans_lt (sub_lt_self 1 hcV₀)
  -- On a unit vector `x` the quadratic form is `1 - c ‖U x‖²`.
  have hUx : re (Inner.inner 𝕜 ((star U * U) x) x) = ‖U x‖ ^ 2 := by
    rw [apply_norm_sq_eq_inner_adjoint_left U x, star_eq_adjoint, mul_def]
  have hre : re (Inner.inner 𝕜 ((1 - (c : 𝕜) • (star U * U)) x) x) = 1 - c * ‖U x‖ ^ 2 := by
    rw [← hUx]
    simp [inner_sub_left, inner_smul_left, hx]
  have h₁ : ‖U x‖ ≤ ‖U‖ := by simpa [hx] using U.le_opNorm x
  have h₂ : 1 ≤ ‖V‖ * ‖U x‖ := by
    calc 1 = ‖V (U x)‖ := by rw [← comp_apply, ← mul_def, Units.inv_mul, one_apply_eq_self, hx]
      _ ≤ ‖V‖ * ‖U x‖ := V.le_opNorm _
  have hc : c * ‖U‖ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hc0 : 0 ≤ c := by positivity
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) hc0
  have h₄ : (‖V‖ ^ 2)⁻¹ ≤ ‖U x‖ ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow, mul_comm]
    exact one_le_pow₀ h₂
  rw [hre, abs_of_nonneg (by linarith)]
  linarith [mul_le_mul_of_nonneg_left h₄ hc0]

end ContinuousLinearMap
