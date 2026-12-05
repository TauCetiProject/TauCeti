/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Coefficient bounds from growth bounds

If `f : ℍ → ℂ` has period `h > 0`, is holomorphic and bounded at `i∞`, and satisfies
`|f(z)| ≤ C / Im(z)^e` on all of `ℍ`, then the coefficients of its `q`-expansion are `O(n^e)`.
The proof integrates over the horizontal line at height `1/n`.

This adapts Mathlib's `qExpansion_coeff_isBigO_of_norm_isBigO`, which requires
`ModularFormClass`, to any periodic holomorphic function bounded at `i∞`, so that it also applies
to forms of half-integral weight.

## Main results

* `TauCeti.UpperHalfPlane.qExpansion_coeff_isBigO_of_norm_le`: the coefficient bound.
-/

public section

open Complex Filter Asymptotics
open UpperHalfPlane hiding I
open scoped Real Manifold

namespace TauCeti.UpperHalfPlane

/-- **Coefficient bound from a growth bound.** If `f : ℍ → ℂ` has period `h > 0`, is holomorphic and
bounded at `i∞`, and satisfies `|f(z)| ≤ C / Im(z)^e`, then the coefficients of its `q`-expansion
are `O(n^e)`: integrate over the horizontal line at height `1/n`. This adapts Mathlib's
`qExpansion_coeff_isBigO_of_norm_isBigO`, which requires `ModularFormClass`, to any periodic
holomorphic function. -/
theorem qExpansion_coeff_isBigO_of_norm_le {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f)
    {C e : ℝ} (hC : ∀ z : ℍ, ‖f z‖ ≤ C / z.im ^ e) :
    (fun n : ℕ ↦ (qExpansion h f).coeff n) =O[atTop] fun n ↦ (n : ℝ) ^ e := by
  refine IsBigO.of_bound (Real.exp (2 * π / h) * C) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- the coefficient is the integral over the horizontal line at height `1/n`
  rw [qExpansion_coeff_eq_intervalIntegral hh hfper hfhol hfbdd n (inv_pos.mpr hn'),
    norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _), norm_div, norm_one, norm_real,
    Real.norm_of_nonneg hh.le]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (2 * π / h) * (C * (n : ℝ) ^ e)) fun u _ ↦ ?_) (by positivity)).trans_eq
    (by rw [sub_zero, abs_of_pos hh]; field_simp)
  have him : ((u : ℂ) + (n : ℝ)⁻¹ * I).im = (n : ℝ)⁻¹ := by simp
  have hq : ‖1 / Function.Periodic.qParam h ((u : ℂ) + (n : ℝ)⁻¹ * I) ^ n‖ =
      Real.exp (2 * π / h) := by
    rw [norm_div, norm_one, norm_pow, Function.Periodic.norm_qParam, ← Real.exp_natCast_mul, him]
    simp [field, ← Real.exp_neg]
  have hbd (w : ℍ) (hw : (w : ℂ) = (u : ℂ) + (n : ℝ)⁻¹ * I) : ‖f w‖ ≤ C * (n : ℝ) ^ e := by
    have h := hC w
    rwa [← UpperHalfPlane.coe_im, hw, him, Real.inv_rpow hn'.le, div_inv_eq_mul] at h
  rw [norm_mul, hq]
  gcongr
  exact hbd _ rfl

end TauCeti.UpperHalfPlane
