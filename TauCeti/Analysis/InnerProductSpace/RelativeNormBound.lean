/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Normed.Group.RelativeApproximation

/-!
# Cauchy–Schwarz with a relative norm bound

A linear bound on the norm of a residual gives a quadratic bound on its pairing with the step.

In particular, if `y` is within `δ ‖s‖` of `s`, then `⟪y, s⟫ ≥ (1 - δ) ‖s‖²` and
`‖y‖ ≤ (1 + δ) ‖s‖`. If moreover `s ≠ 0` and `δ < 1`, then `⟪y, s⟫ > 0`, the ratios
`m = ⟪y, s⟫ / ‖s‖²` and `M = ‖y‖² / ⟪y, s⟫` are close to `1` when `δ` is small, and
`M - log m - 1 ≤ δ (4 + δ) / (1 - δ)`
(`TauCeti.norm_sq_div_inner_sub_log_sub_one_le`). For a quasi-Newton step `s` with gradient change
`y`, `M - log m - 1` is the term by which the BFGS update can increase `trace B - log (det B)`
(Nocedal–Wright, (6.50)), and this bound is the estimate (6.56)–(6.58) in their proof that BFGS
converges superlinearly.

For a perturbation of `a` to `d`, `TauCeti.norm_sub_smul_le_of_norm_sub_le` changes the
reference norm from `‖a‖` to `‖d‖`. If `r` is orthogonal to `a`,
`TauCeti.norm_inner_le_of_norm_sub_le_of_inner_eq_zero` bounds the magnitude of `⟪d, r⟫`.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, proof of
  Theorem 6.6, pp. 158–160.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

/-- If `‖a‖ ≤ c * ‖q‖`, then Cauchy–Schwarz bounds the pairing by `c * ‖q‖²`. -/
theorem norm_inner_le_mul_norm_sq_of_norm_le {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {a q : E} {c : ℝ}
    (h : ‖a‖ ≤ c * ‖q‖) : ‖inner 𝕜 a q‖ ≤ c * ‖q‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  exact (norm_inner_le_norm a q).trans (mul_le_mul_of_nonneg_right h (norm_nonneg q))

section Relative

open scoped InnerProductSpace

variable {𝕜 F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- If `d` is within `δ ‖a‖` of `a` and `δ ≤ 1`, then rescaling `a` by `1 - δ²` gives a
comparison with the same relative error measured against `d`. -/
theorem norm_sub_smul_le_of_norm_sub_le {a d : F} {δ : ℝ} (h₁ : δ ≤ 1)
    (h : ‖d - a‖ ≤ δ * ‖a‖) :
    ‖d - ((1 - δ ^ 2 : ℝ) : 𝕜) • a‖ ≤ δ * ‖d‖ := by
  by_cases ha : ‖a‖ = 0
  · have hd : ‖d‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      simpa only [ha, mul_zero] using (one_sub_mul_norm_le_and_norm_le_one_add_mul_norm h).2
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul, ha, hd, mul_zero, add_zero, le_refl]
  have hδ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h)
    ((norm_nonneg a).lt_of_ne (Ne.symm ha))
  have hc : 0 ≤ 1 - δ ^ 2 := sub_nonneg.mpr (pow_le_one₀ hδ h₁)
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq (𝕜 := 𝕜)] at hs
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul, norm_smul,
    RCLike.norm_ofReal, abs_of_nonneg hc]
  linarith only [mul_le_mul_of_nonneg_left hs hc]

/-- If `d` is within `δ ‖a‖` of `a` and `r` is orthogonal to `a`, then the magnitude of
the inner product of `d` and `r` is at most `δ ‖d‖ ‖r‖`. -/
theorem norm_inner_le_of_norm_sub_le_of_inner_eq_zero {a d r : F} {δ : ℝ}
    (h : ‖d - a‖ ≤ δ * ‖a‖) (hr : ⟪a, r⟫_𝕜 = 0) :
    ‖⟪d, r⟫_𝕜‖ ≤ ‖d‖ * (δ * ‖r‖) := by
  rcases le_total δ 1 with h₁ | h₁
  · have he := norm_inner_le_norm (𝕜 := 𝕜) (d - ((1 - δ ^ 2 : ℝ) : 𝕜) • a) r
    simp only [inner_sub_left, inner_smul_left, hr, mul_zero, sub_zero] at he
    exact he.trans ((mul_le_mul_of_nonneg_right (norm_sub_smul_le_of_norm_sub_le h₁ h)
      (norm_nonneg r)).trans_eq (by ring))
  · exact (norm_inner_le_norm (𝕜 := 𝕜) d r).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (norm_nonneg r) h₁) (norm_nonneg d))

end Relative

section Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s y : E} {δ : ℝ}

/-- If `‖y - s‖ ≤ δ * ‖s‖`, then `⟪y, s⟫ ≥ (1 - δ) * ‖s‖²`. -/
theorem mul_norm_sq_le_inner_of_norm_sub_le (h : ‖y - s‖ ≤ δ * ‖s‖) :
    (1 - δ) * ‖s‖ ^ 2 ≤ ⟪y, s⟫ := by
  have h1 := neg_le_of_abs_le (norm_inner_le_mul_norm_sq_of_norm_le (𝕜 := ℝ) h)
  have h2 : ⟪y, s⟫ = ‖s‖ ^ 2 + ⟪y - s, s⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  rw [h2]
  linarith

/-- **The curvature term of a nearly secant pair.** If `y` is within `δ ‖s‖` of `s ≠ 0`, with
`δ < 1`, then the ratios `M = ‖y‖² / ⟪y, s⟫` and `m = ⟪y, s⟫ / ‖s‖²` satisfy
`M - log m - 1 ≤ δ (4 + δ) / (1 - δ)`: indeed `m ≥ 1 - δ` and `M ≤ (1 + δ)² / (1 - δ)`. -/
theorem norm_sq_div_inner_sub_log_sub_one_le (hs : s ≠ 0) (hδ : δ < 1)
    (h : ‖y - s‖ ≤ δ * ‖s‖) :
    ‖y‖ ^ 2 / ⟪y, s⟫ - Real.log (⟪y, s⟫ / ‖s‖ ^ 2) - 1 ≤ δ * (4 + δ) / (1 - δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hinner := mul_norm_sq_le_inner_of_norm_sub_le h
  have hpos : 0 < ⟪y, s⟫ := lt_of_lt_of_le (by positivity) hinner
  -- `M ≤ (1 + δ)² / (1 - δ)`, from `‖y‖ ≤ (1 + δ) ‖s‖`.
  have hy := (one_sub_mul_norm_le_and_norm_le_one_add_mul_norm h).2
  have hM : ‖y‖ ^ 2 / ⟪y, s⟫ ≤ (1 + δ) ^ 2 / (1 - δ) := by
    rw [div_le_div_iff₀ hpos h1δ]
    have hy2 : ‖y‖ ^ 2 ≤ (1 + δ) ^ 2 * ‖s‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
    nlinarith [mul_le_mul_of_nonneg_left hinner (sq_nonneg (1 + δ))]
  -- `log m ≥ log (1 - δ) ≥ 1 - (1 - δ)⁻¹`.
  have hm : 1 - δ ≤ ⟪y, s⟫ / ‖s‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact hinner
  have hlog := (Real.one_sub_inv_le_log_of_pos h1δ).trans (Real.log_le_log h1δ hm)
  have hid : (1 + δ) ^ 2 / (1 - δ) - (1 - (1 - δ)⁻¹) - 1 = δ * (4 + δ) / (1 - δ) := by
    field_simp
    ring
  linarith

end Real

end TauCeti
