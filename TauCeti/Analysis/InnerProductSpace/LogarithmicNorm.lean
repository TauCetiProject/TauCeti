/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Normed.Algebra.LogarithmicNorm

/-!
# The logarithmic norm on an inner product space

For a bounded operator `T` on a nonzero inner product space, the logarithmic norm
`μ(T) = inf_{τ > 0} (‖1 + τ T‖ - 1) / τ` (`TauCeti.logNorm`) is the numerical abscissa
`sup_{‖v‖ = 1} re ⟪v, T v⟫`: from `‖(1 + τ T) v‖² = ‖v‖² + 2 τ re ⟪v, T v⟫ + τ² ‖T v‖²`.

## Main results

* `ContinuousLinearMap.re_inner_apply_self_le_logNorm_mul`: `re ⟪v, T v⟫ ≤ μ(T) ‖v‖²` for every
  vector `v`.
* `ContinuousLinearMap.logNorm_le_of_forall_re_inner_le`: on a nonzero space, a bound
  `re ⟪v, T v⟫ ≤ ω ‖v‖²` for every `v` gives `μ(T) ≤ ω`.

## References

* W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003, §I.2.3, (2.30), p. 33.
-/

public section

open TauCeti

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The real part of the numerical range is bounded by the logarithmic norm:
`re ⟪v, T v⟫ ≤ μ(T) ‖v‖²` for every vector `v`. -/
theorem re_inner_apply_self_le_logNorm_mul (T : E →L[𝕜] E) (v : E) :
    RCLike.re ⟪v, T v⟫ ≤ logNorm 𝕜 T * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ ^ 2 := by positivity
  rw [← div_le_iff₀ hv']
  refine le_logNorm_of_forall_one_add_mul_le fun τ _ ↦ ?_
  -- `‖v‖² + τ re ⟪v, T v⟫ = re ⟪v, (1 + τ T) v⟫ ≤ ‖v‖ ‖(1 + τ T) v‖ ≤ ‖1 + τ T‖ ‖v‖²`.
  have h : ‖v‖ ^ 2 + τ * RCLike.re ⟪v, T v⟫ ≤ ‖1 + (τ : 𝕜) • T‖ * ‖v‖ ^ 2 := by
    calc ‖v‖ ^ 2 + τ * RCLike.re ⟪v, T v⟫ = RCLike.re ⟪v, (1 + (τ : 𝕜) • T) v⟫ := by
          simp [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      _ ≤ ‖v‖ * ‖(1 + (τ : 𝕜) • T) v‖ := re_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖1 + (τ : 𝕜) • T‖ * ‖v‖) := by gcongr; exact (1 + (τ : 𝕜) • T).le_opNorm v
      _ = ‖1 + (τ : 𝕜) • T‖ * ‖v‖ ^ 2 := by ring
  rw [mul_div_assoc', ← le_sub_iff_add_le', div_le_iff₀ hv']
  linarith

/-- On a nonzero inner product space, if `re ⟪v, T v⟫ ≤ ω ‖v‖²` for every `v`, then the
logarithmic norm satisfies `μ(T) ≤ ω`. -/
theorem logNorm_le_of_forall_re_inner_le [Nontrivial E] (T : E →L[𝕜] E) {ω : ℝ}
    (h : ∀ v, RCLike.re ⟪v, T v⟫ ≤ ω * ‖v‖ ^ 2) : logNorm 𝕜 T ≤ ω := by
  refine logNorm_le_of_forall_norm_one_add_smul_le (C := ‖T‖ ^ 2 / 2) T fun τ hτ ↦ ?_
  set X := 1 + 2 * τ * ω + τ ^ 2 * ‖T‖ ^ 2
  -- `‖(1 + τ T) v‖² = ‖v‖² + 2 τ re ⟪v, T v⟫ + τ² ‖T v‖² ≤ X ‖v‖²`.
  have hsq (v : E) : ‖(1 + (τ : 𝕜) • T) v‖ ^ 2 ≤ X * ‖v‖ ^ 2 := by
    have hTv : ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    have h1 : ‖(1 + (τ : 𝕜) • T) v‖ ^ 2 =
        ‖v‖ ^ 2 + 2 * (τ * RCLike.re ⟪v, T v⟫) + τ ^ 2 * ‖T v‖ ^ 2 := by
      rw [add_apply, one_def, id_apply, smul_apply, norm_add_sq (𝕜 := 𝕜), inner_smul_right,
        RCLike.re_ofReal_mul, norm_smul, RCLike.norm_ofReal, abs_of_pos hτ, mul_pow]
    rw [h1]
    have := h v
    have : ‖T v‖ ^ 2 ≤ (‖T‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTv 2
    nlinarith
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv' : 0 < ‖v‖ ^ 2 := by positivity
  have hX : 0 ≤ X := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (hsq v)) hv'
  -- With `c = (1 + X) / 2`, `X ≤ c²` gives `‖(1 + τ T) v‖ ≤ c ‖v‖`.
  have hc : 0 ≤ (1 + X) / 2 := by positivity
  have hle : ‖1 + (τ : 𝕜) • T‖ ≤ (1 + X) / 2 := by
    refine opNorm_le_bound _ hc fun w ↦ ?_
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    calc ‖(1 + (τ : 𝕜) • T) w‖ ^ 2 ≤ X * ‖w‖ ^ 2 := hsq w
      _ ≤ ((1 + X) / 2 * ‖w‖) ^ 2 := by
        rw [mul_pow]
        gcongr
        nlinarith [sq_nonneg (1 - X)]
  linarith

end ContinuousLinearMap
