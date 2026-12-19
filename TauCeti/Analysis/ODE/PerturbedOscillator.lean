/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.SpecialFunctions.Trigonometric.CosSinCombination

/-!
# Perturbations of the harmonic oscillator

A solution of `u'' = -(1 + ε(t)) u` with a small coefficient `ε` stays close to the solution
`u(0) cos t + u'(0) sin t` of the unperturbed equation `u'' = -u` with the same initial data.
Grönwall's inequality in both time directions
(`TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le`), applied to the difference of the two
state vectors `(u, u')` in the maximum norm, gives the explicit bound: if `|ε| ≤ δ` on `[-T, T]`,
then for `|t| ≤ T` both the position and the velocity differ from those of the unperturbed
solution by at most `δ (|u(0)| + |u'(0)|) exp ((1 + δ) |t|)`.

This is the comparison behind the bulk asymptotics of Hermite functions: rescaled near the centre,
the Hermite equation `ψ'' = (x² - (2n + 1)) ψ` becomes such a perturbation, with `ε = O(1/n)`
uniformly on compact sets.

## Main results

* `TauCeti.max_abs_sub_cos_sin_le_of_hasDerivAt`: the comparison bound for the state.
* `TauCeti.abs_sub_cos_sin_le_of_hasDerivAt`: the comparison bound for the position.
* `TauCeti.abs_deriv_sub_cos_sin_le_of_hasDerivAt`: the comparison bound for the velocity.
-/

public section

open Set Real

namespace TauCeti

variable {u u' ε : ℝ → ℝ} {T δ : ℝ}

/-- The pointwise bound on the derivative of the difference of the state vectors: if `|e| ≤ δ`
and the unperturbed position `v` has `|v| ≤ A`, then the derivative
`(p' - v', -(1 + e) p + v)` of the difference `(p - v, p' - v')` has maximum norm at most
`(1 + δ)` times the norm of the difference plus `δ A`. -/
private theorem norm_perturbed_deriv_le {p p' e v v' A δ : ℝ} (he : |e| ≤ δ) (hδ : 0 ≤ δ)
    (hv : |v| ≤ A) :
    ‖((p' - v', -(1 + e) * p - -v) : ℝ × ℝ)‖ ≤ (1 + δ) * ‖((p - v, p' - v') : ℝ × ℝ)‖ + δ * A := by
  set N := ‖((p - v, p' - v') : ℝ × ℝ)‖
  have h1 : |p - v| ≤ N := by simp only [N, Prod.norm_def, Real.norm_eq_abs, le_max_left]
  have h2 : |p' - v'| ≤ N := by simp only [N, Prod.norm_def, Real.norm_eq_abs, le_max_right]
  have hp : |p| ≤ N + A := by
    calc |p| = |(p - v) + v| := by rw [sub_add_cancel]
      _ ≤ N + A := (abs_add_le _ _).trans (add_le_add h1 hv)
  have hep : |e * p| ≤ δ * N + δ * A := by
    rw [abs_mul, ← mul_add]
    exact mul_le_mul he hp (abs_nonneg _) hδ
  have hδN := mul_nonneg hδ (norm_nonneg ((p - v, p' - v') : ℝ × ℝ))
  have hδA : 0 ≤ δ * A := mul_nonneg hδ ((abs_nonneg _).trans hv)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    linarith
  · rw [Real.norm_eq_abs]
    calc |-(1 + e) * p - -v| = |-(p - v) - e * p| := by congr 1; ring
      _ ≤ |-(p - v)| + |e * p| := abs_sub _ _
      _ ≤ (1 + δ) * N + δ * A := by rw [abs_neg]; linarith

/-- **Comparison with the harmonic oscillator.** If `u'' = -(1 + ε) u` with `|ε| ≤ δ` on
`[-T, T]`, then on that interval the state `(u, u')` differs from the state of the unperturbed
solution `u 0 * cos t + u' 0 * sin t`, in the maximum norm, by at most
`δ (|u 0| + |u' 0|) exp ((1 + δ) |t|)`. -/
theorem max_abs_sub_cos_sin_le_of_hasDerivAt
    (hu : ∀ t ∈ Icc (-T) T, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc (-T) T, HasDerivAt u' (-(1 + ε t) * u t) t)
    (hε : ∀ t ∈ Icc (-T) T, |ε t| ≤ δ) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    max |u t - (u 0 * cos t + u' 0 * sin t)| |u' t - (u' 0 * cos t - u 0 * sin t)| ≤
      δ * (|u 0| + |u' 0|) * exp ((1 + δ) * |t|) := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hε 0 h0)
  set A := |u 0| + |u' 0|
  -- the difference of the state vectors and its derivative
  set f : ℝ → ℝ × ℝ := fun s ↦ (u s - (u 0 * cos s + u' 0 * sin s),
    u' s - (u' 0 * cos s - u 0 * sin s)) with hf
  set f' : ℝ → ℝ × ℝ := fun s ↦ (u' s - (u' 0 * cos s - u 0 * sin s),
    -(1 + ε s) * u s - (-(u 0 * cos s + u' 0 * sin s))) with hf'
  have hderiv : ∀ s ∈ Icc (-T) T, HasDerivAt f (f' s) s := fun s hs ↦ by
    have h1 := (hu s hs).sub (((hasDerivAt_cos s).const_mul (u 0)).add
      ((hasDerivAt_sin s).const_mul (u' 0)))
    have h2 := (hu' s hs).sub (((hasDerivAt_cos s).const_mul (u' 0)).sub
      ((hasDerivAt_sin s).const_mul (u 0)))
    refine (h1.prodMk h2).congr_deriv ?_
    simp only [hf', Prod.mk.injEq]
    constructor <;> ring
  -- two-sided Grönwall from the time `0`, where the two states agree
  have hgron := norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0) (K := 1 + δ)
    (ε := δ * A) h0 (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) (by simp [hf])
    (fun s hs ↦ norm_perturbed_deriv_le (hε s hs) hδ (abs_mul_cos_add_mul_sin_le _ _ s)) t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 (by positivity)] at hgron
  have hexp : 0 ≤ exp ((1 + δ) * |t|) - 1 := by
    rw [sub_nonneg]; exact one_le_exp (by positivity)
  calc max |u t - (u 0 * cos t + u' 0 * sin t)| |u' t - (u' 0 * cos t - u 0 * sin t)|
      = ‖f t‖ := by simp only [hf, Prod.norm_def, Real.norm_eq_abs]
    _ ≤ 0 * exp ((1 + δ) * |t|) + δ * A / (1 + δ) * (exp ((1 + δ) * |t|) - 1) := hgron
    _ ≤ δ * A * exp ((1 + δ) * |t|) := by
      rw [zero_mul, zero_add]
      calc δ * A / (1 + δ) * (exp ((1 + δ) * |t|) - 1) ≤ δ * A * (exp ((1 + δ) * |t|) - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hexp
            exact div_le_self (by positivity) (by linarith)
        _ ≤ δ * A * exp ((1 + δ) * |t|) := by
            have : 0 ≤ δ * A := by positivity
            nlinarith

/-- **Comparison with the harmonic oscillator, position.** If `u'' = -(1 + ε) u` with
`|ε| ≤ δ` on `[-T, T]`, then for `|t| ≤ T`,
`|u t - (u 0 cos t + u' 0 sin t)| ≤ δ (|u 0| + |u' 0|) exp ((1 + δ) |t|)`. -/
theorem abs_sub_cos_sin_le_of_hasDerivAt
    (hu : ∀ t ∈ Icc (-T) T, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc (-T) T, HasDerivAt u' (-(1 + ε t) * u t) t)
    (hε : ∀ t ∈ Icc (-T) T, |ε t| ≤ δ) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    |u t - (u 0 * cos t + u' 0 * sin t)| ≤ δ * (|u 0| + |u' 0|) * exp ((1 + δ) * |t|) :=
  (le_max_left _ _).trans (max_abs_sub_cos_sin_le_of_hasDerivAt hu hu' hε ht)

/-- **Comparison with the harmonic oscillator, velocity.** If `u'' = -(1 + ε) u` with
`|ε| ≤ δ` on `[-T, T]`, then for `|t| ≤ T`,
`|u' t - (u' 0 cos t - u 0 sin t)| ≤ δ (|u 0| + |u' 0|) exp ((1 + δ) |t|)`. -/
theorem abs_deriv_sub_cos_sin_le_of_hasDerivAt
    (hu : ∀ t ∈ Icc (-T) T, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc (-T) T, HasDerivAt u' (-(1 + ε t) * u t) t)
    (hε : ∀ t ∈ Icc (-T) T, |ε t| ≤ δ) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    |u' t - (u' 0 * cos t - u 0 * sin t)| ≤ δ * (|u 0| + |u' 0|) * exp ((1 + δ) * |t|) :=
  (le_max_right _ _).trans (max_abs_sub_cos_sin_le_of_hasDerivAt hu hu' hε ht)

end TauCeti
