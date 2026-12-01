/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Quadratic.RealZero

/-!
# Effective lower bounds for the exceptional-zero depletion factor

The relative prime-counting estimates of Gallagher retain the factor
`min 1 ((1 - β) * log x)` in a progression depleted by a real zero `β`. This factor has a
uniform lower bound at scales `x ≥ 2`: apply the effective quadratic zero gap of
Koukoulopoulos, *The Distribution of Prime Numbers*, (12.12), and retain the primitive
conductor even when the character is given at a larger level.

See also P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11
(1970), 329–339, after (29), for the role of the factor in prime counts in progressions.
-/

public section

open Real

namespace DirichletCharacter

/-- The clipped depletion factor at `x ≥ 1` is bounded below by the clipped logarithmic
weight times `conductor ^ (-1/2 - ε)`. The estimate depends on the conductor, not the level
used to present the quadratic character. -/
theorem min_mul_rpow_conductor_le_min_one_sub_mul_log_of_LFunction_eq_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hq : χ.IsQuadratic) (hχ : χ ≠ 1)
    {ε β x : ℝ} (hε : 0 ≤ ε) (hβ : χ.LFunction β = 0) (hx : 1 ≤ x) :
    min 1 (log goldenRatio * ε ^ 2 / 128 * log x) *
      (χ.conductor : ℝ) ^ (-(1 / 2 : ℝ) - ε) ≤ min 1 ((1 - β) * log x) := by
  have hcond : (1 : ℝ) ≤ χ.conductor := by
    exact_mod_cast (by decide : 1 ≤ 3).trans (χ.three_le_conductor_of_ne_one hχ)
  have hpow₀ := rpow_nonneg (zero_le_one.trans hcond) (-(1 / 2 : ℝ) - ε)
  have hlog := log_nonneg hx
  rcases hε.eq_or_lt with rfl | hε
  · have hgap := χ.mul_rpow_conductor_neg_half_sub_le_one_sub_of_LFunction_eq_zero hq hχ
      (ε := 1) one_pos hβ
    have hphi := log_pos one_lt_goldenRatio
    have hβ₁ : 0 ≤ 1 - β := (by positivity : 0 ≤ log goldenRatio * 1 ^ 2 / 128 *
      (χ.conductor : ℝ) ^ (-(1 / 2 : ℝ) - 1)).trans hgap
    simpa only [zero_pow two_ne_zero, mul_zero, zero_div, min_eq_right zero_le_one, zero_mul] using
      le_min zero_le_one (mul_nonneg hβ₁ hlog)
  have hr : -(1 / 2 : ℝ) - ε ≤ 0 := by linarith
  have hpow : (χ.conductor : ℝ) ^ (-(1 / 2 : ℝ) - ε) ≤ 1 := by
    simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hcond hr
  have hgap := χ.mul_rpow_conductor_neg_half_sub_le_one_sub_of_LFunction_eq_zero hq hχ hε hβ
  refine le_min ((mul_le_of_le_one_left hpow₀ (min_le_left _ _)).trans hpow) ?_
  calc
    _ ≤ (log goldenRatio * ε ^ 2 / 128 * log x) *
        (χ.conductor : ℝ) ^ (-(1 / 2 : ℝ) - ε) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hpow₀
    _ ≤ (1 - β) * log x := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hgap hlog

end DirichletCharacter

namespace TauCeti

/-- There is an absolute `C > 0` such that for every nonprincipal quadratic character `χ`, every
real zero `β` of `L(s, χ)` and every `x ≥ 2`, `C / conductor χ ≤ min 1 ((1 - β) * log x)`. -/
theorem exists_pos_div_conductor_le_min_one_sub_mul_log_of_LFunction_eq_zero :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsQuadratic → χ ≠ 1 → ∀ {β x : ℝ}, χ.LFunction β = 0 → 2 ≤ x →
        C / χ.conductor ≤ min 1 ((1 - β) * log x) := by
  let C := min 1 (log goldenRatio * (1 / 2 : ℝ) ^ 2 / 128 * log 2)
  have hphi := log_pos one_lt_goldenRatio
  have hC : 0 < C := lt_min one_pos (by positivity)
  refine ⟨C, hC, fun N _ χ hq hχ β x hβ hx ↦ ?_⟩
  have hgap := χ.min_mul_rpow_conductor_le_min_one_sub_mul_log_of_LFunction_eq_zero hq hχ
    (ε := 1 / 2) (by norm_num) hβ (one_le_two.trans hx)
  have hexp : -(1 / 2 : ℝ) - 1 / 2 = -1 := by norm_num
  have hcond : (0 : ℝ) < χ.conductor :=
    Nat.cast_pos.mpr ((by decide : 0 < 3).trans_le (χ.three_le_conductor_of_ne_one hχ))
  rw [hexp, rpow_neg_one, ← div_eq_mul_inv] at hgap
  calc
    C / χ.conductor ≤ min 1 (log goldenRatio * (1 / 2 : ℝ) ^ 2 / 128 * log x) / χ.conductor :=
      div_le_div_of_nonneg_right (min_le_min_left 1
        (mul_le_mul_of_nonneg_left (log_le_log zero_lt_two hx) (by positivity))) hcond.le
    _ ≤ _ := hgap

/-- There is an absolute `C > 0` such that for every nonprincipal quadratic character `χ` modulo
`N`, every real zero `β` of `L(s, χ)` and every `x ≥ 2`, `C / N ≤ min 1 ((1 - β) * log x)`. This
holds even when `χ` is imprimitive modulo `N`. -/
theorem exists_pos_div_level_le_min_one_sub_mul_log_of_LFunction_eq_zero :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsQuadratic → χ ≠ 1 → ∀ {β x : ℝ}, χ.LFunction β = 0 → 2 ≤ x →
        C / N ≤ min 1 ((1 - β) * log x) := by
  obtain ⟨C, hC, h⟩ := exists_pos_div_conductor_le_min_one_sub_mul_log_of_LFunction_eq_zero
  refine ⟨C, hC, fun N _ χ hq hχ β x hβ hx ↦ (div_le_div_of_nonneg_left hC.le ?_
    (Nat.cast_le.mpr χ.conductor_le_level)).trans (h N χ hq hχ hβ hx)⟩
  exact Nat.cast_pos.mpr ((by decide : 0 < 3).trans_le (χ.three_le_conductor_of_ne_one hχ))

end TauCeti
