/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flatness of `exp (-1 / x)` at zero

The function `e = expNegInvGlue`, equal to `exp (-1 / x)` for `x > 0` and to `0` for `x ≤ 0`,
vanishes at `0` together with all its derivatives, faster than every power of `x`. Precisely:

* every derivative of `x ↦ p(x⁻¹) e(x)`, for a polynomial `p`, is of the same form
  (`expNegInvGlue.exists_iteratedDeriv_polynomial_eval_inv_mul`); in particular every derivative
  of `e` is a polynomial in `x⁻¹` times `e`
  (`expNegInvGlue.exists_iteratedDeriv_eq_polynomial_eval_inv_mul`), so it vanishes on `(-∞, 0]`
  (`expNegInvGlue.iteratedDeriv_eq_zero_of_nonpos`);
* `x⁻ᵐ e⁽ʲ⁾(x) → 0` as `x → 0`, for every `m` and `j`
  (`expNegInvGlue.tendsto_inv_pow_mul_iteratedDeriv`), and `x ↦ x⁻ᵐ e⁽ʲ⁾(x)` is continuous
  (`expNegInvGlue.continuous_inv_pow_mul_iteratedDeriv`);
* on every bounded interval, `|e⁽ʲ⁾(x)| ≤ C |x|ᵐ`
  (`expNegInvGlue.exists_abs_iteratedDeriv_le_mul_pow`);
* so for a weight `G` of polynomial growth `G(x) ≤ c x⁻ᵏ` on a collar `(0, x₀]` of the face
  `x = 0`, every weighted supremum `sup_{0 < x ≤ x₀} G(x) x⁻ᵐ |e⁽ʲ⁾(x)|` is finite
  (`expNegInvGlue.biSup_mul_inv_pow_mul_eNorm_iteratedDeriv_ne_top`).

This is the model of a perturbation that is flat on a true face in the sense of Floer's spaces
`C_ε`: every weighted collar supremum `sup_{0 < x ≤ x₀} G(x) x⁻ᵐ |e⁽ʲ⁾(x)|` is finite, the kind of
bound that the weights of the face-flat carrier `TauCeti.FaceFlatCarrier` impose on its elements.
Vanishing on the face is not enough for this. The identity `x ↦ x` vanishes at `0`, but
`x⁻ᵐ · x = x¹⁻ᵐ` is unbounded on `(0, x₀]` for `m ≥ 2`.

Mathlib proves the smoothness of `expNegInvGlue` by showing that `x ↦ p(x⁻¹) e(x)` has derivative
`x ↦ q(x⁻¹) e(x)` for the polynomial `q = X² (p - p')`
(`expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul`), and that these functions tend to `0` at `0`
(`expNegInvGlue.tendsto_polynomial_inv_mul_zero`). The results here iterate these two facts.

## References

* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math. 41
  (1988), 775–813, Section 5.
-/

public section

open Filter Polynomial Set
open scoped ENNReal Topology

namespace expNegInvGlue

/-- The derivatives of `x ↦ p(x⁻¹) expNegInvGlue x` are of the same form. -/
theorem exists_iteratedDeriv_polynomial_eval_inv_mul (j : ℕ) (p : ℝ[X]) :
    ∃ q : ℝ[X], iteratedDeriv j (fun x ↦ p.eval x⁻¹ * expNegInvGlue x) =
      fun x ↦ q.eval x⁻¹ * expNegInvGlue x := by
  induction j generalizing p with
  | zero => exact ⟨p, iteratedDeriv_zero⟩
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih (X ^ 2 * (p - derivative p))
    refine ⟨q, ?_⟩
    rw [iteratedDeriv_succ', ← hq]
    congr 1
    exact funext fun x ↦ (hasDerivAt_polynomial_eval_inv_mul p x).deriv

/-- Every derivative of `expNegInvGlue` is a polynomial in `x⁻¹` times `expNegInvGlue`. -/
theorem exists_iteratedDeriv_eq_polynomial_eval_inv_mul (j : ℕ) :
    ∃ q : ℝ[X], iteratedDeriv j expNegInvGlue = fun x ↦ q.eval x⁻¹ * expNegInvGlue x := by
  simpa using exists_iteratedDeriv_polynomial_eval_inv_mul j 1

/-- Every derivative of `expNegInvGlue` vanishes on `(-∞, 0]`, the point `0` included. -/
@[simp]
theorem iteratedDeriv_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) (j : ℕ) :
    iteratedDeriv j expNegInvGlue x = 0 := by
  obtain ⟨q, hq⟩ := exists_iteratedDeriv_eq_polynomial_eval_inv_mul j
  simp [hq, zero_of_nonpos hx]

/-- **Flatness at zero.** Every derivative of `expNegInvGlue` tends to `0` at `0` faster than
every power of `x`: `x⁻ᵐ e⁽ʲ⁾(x) → 0`. -/
theorem tendsto_inv_pow_mul_iteratedDeriv (m j : ℕ) :
    Tendsto (fun x ↦ x⁻¹ ^ m * iteratedDeriv j expNegInvGlue x) (𝓝 0) (𝓝 0) := by
  obtain ⟨q, hq⟩ := exists_iteratedDeriv_eq_polynomial_eval_inv_mul j
  refine (tendsto_polynomial_inv_mul_zero (X ^ m * q)).congr fun x ↦ ?_
  simp [hq, mul_assoc]

/-- The function `x ↦ x⁻ᵐ e⁽ʲ⁾(x)`, extended by its limit `0` at `0`, is continuous. -/
theorem continuous_inv_pow_mul_iteratedDeriv (m j : ℕ) :
    Continuous fun x ↦ x⁻¹ ^ m * iteratedDeriv j expNegInvGlue x := by
  obtain ⟨q, hq⟩ := exists_iteratedDeriv_eq_polynomial_eval_inv_mul j
  convert continuous_polynomial_eval_inv_mul (X ^ m * q) using 2 with x
  simp [hq, mul_assoc]

/-- **Flatness at zero, uniformly on bounded intervals.** For every order `j`, power `m` and radius
`r`, the `j`-th derivative of `expNegInvGlue` is bounded by a constant times `|x|ᵐ` on `[-r, r]`. -/
theorem exists_abs_iteratedDeriv_le_mul_pow (m j : ℕ) (r : ℝ) :
    ∃ C, ∀ x, |x| ≤ r → |iteratedDeriv j expNegInvGlue x| ≤ C * |x| ^ m := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (continuous_inv_pow_mul_iteratedDeriv m j).continuousOn
  refine ⟨C, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (abs_le.1 hx))
    simp only [iteratedDeriv_eq_zero_of_nonpos le_rfl, abs_zero]
    positivity
  have h := hC x (abs_le.1 hx)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_inv] at h
  have hpos : 0 < |x| ^ m := pow_pos (abs_pos.2 hx0) m
  calc |iteratedDeriv j expNegInvGlue x|
      = |x| ^ m * ((|x|)⁻¹ ^ m * |iteratedDeriv j expNegInvGlue x|) := by
        rw [inv_pow, mul_inv_cancel_left₀ hpos.ne']
    _ ≤ |x| ^ m * C := mul_le_mul_of_nonneg_left h hpos.le
    _ = C * |x| ^ m := mul_comm _ _

/-- **Weighted suprema of `exp (-1 / x)` on a collar are finite.** For a weight `G` of polynomial
growth `G(x) ≤ c x⁻ᵏ` on the collar `(0, x₀]` of the face `x = 0`, the weighted supremum
`sup_{0 < x ≤ x₀} G(x) x⁻ᵐ |e⁽ʲ⁾(x)|` of every derivative of `e = expNegInvGlue` is finite, for
every power `m`. A weight bounded up to the face is the case `k = 0`. -/
theorem biSup_mul_inv_pow_mul_eNorm_iteratedDeriv_ne_top {G : ℝ → ℝ≥0∞} {x₀ : ℝ} {c : ℝ≥0∞} {k : ℕ}
    (hc : c ≠ ∞) (hG : ∀ x ∈ Ioc 0 x₀, G x ≤ c * (ENNReal.ofReal x)⁻¹ ^ k) (m j : ℕ) :
    ⨆ x ∈ Ioc 0 x₀, G x * (ENNReal.ofReal x)⁻¹ ^ m * ‖iteratedDeriv j expNegInvGlue x‖ₑ ≠ ∞ := by
  obtain ⟨C, hC⟩ := exists_abs_iteratedDeriv_le_mul_pow (k + m) j x₀
  refine ne_top_of_le_ne_top (b := c * ENNReal.ofReal C) (by finiteness) (iSup₂_le fun x hx ↦ ?_)
  have hx0 : 0 < x := hx.1
  have hle : ‖iteratedDeriv j expNegInvGlue x‖ₑ ≤
      ENNReal.ofReal C * ENNReal.ofReal x ^ (k + m) := by
    rw [← ENNReal.ofReal_pow hx0.le, ← ENNReal.ofReal_mul' (by positivity),
      Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hC x (by rw [abs_of_pos hx0]; exact hx.2)
    rwa [abs_of_pos hx0] at this
  have hx' : ENNReal.ofReal x ^ (k + m) ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hx0).ne'
  have hcancel : (ENNReal.ofReal x)⁻¹ ^ (k + m) * ENNReal.ofReal x ^ (k + m) = 1 := by
    rw [← ENNReal.inv_pow]
    exact ENNReal.inv_mul_cancel hx' (by finiteness)
  calc G x * (ENNReal.ofReal x)⁻¹ ^ m * ‖iteratedDeriv j expNegInvGlue x‖ₑ
      ≤ c * (ENNReal.ofReal x)⁻¹ ^ k * (ENNReal.ofReal x)⁻¹ ^ m *
          (ENNReal.ofReal C * ENNReal.ofReal x ^ (k + m)) := by
        gcongr
        exact hG x hx
    _ = c * ENNReal.ofReal C *
          ((ENNReal.ofReal x)⁻¹ ^ (k + m) * ENNReal.ofReal x ^ (k + m)) := by ring
    _ = c * ENNReal.ofReal C := by rw [hcancel, mul_one]

end expNegInvGlue
