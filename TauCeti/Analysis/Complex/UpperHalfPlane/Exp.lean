/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty

/-!
# The exponential `e^{2π i (x τ + y)}` at `i∞`

As `Im τ → ∞` on the upper half-plane, with no restriction on `Re τ`, the exponential
`e^{2π i (x τ + y)}` for real `x` and a fixed complex shift `y` tends to zero exactly when
`x > 0`. For `x > 0` and `Im y ≥ 0` it has norm less than one on the upper half-plane. This
complements `Mathlib.Analysis.Complex.UpperHalfPlane.Exp`.

The identities and norm formulas for `q = e^{2π i τ}` that hold for every complex `τ` are in
`TauCeti.Analysis.SpecialFunctions.Exp.Periodic`, and the norm criteria characterising the upper
half-plane by `|q| < 1` are in `TauCeti.Analysis.Complex.Periodic.Basic`, beside the `q`-parameter
of positive width.

## Main results

* `TauCeti.UpperHalfPlane.tendsto_exp_two_pi_I_mul_add_iff`: for real `x` and a fixed complex
  shift `y`, `e^{2π i (x τ + y)} → 0` as `Im τ → ∞` iff `x > 0`.
* `TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul_add_lt_one`: for `x > 0` and `Im y ≥ 0`,
  `‖e^{2π i (x τ + y)}‖ < 1` on the upper half-plane.
-/

public section

open Complex
open UpperHalfPlane hiding I
open scoped Real

namespace TauCeti.UpperHalfPlane

/-- For real `x` and a fixed complex shift `y`, `e^{2π i (x τ + y)}` tends to zero as
`Im τ → ∞` (with no restriction on `Re τ`) exactly when `x > 0`. -/
@[simp]
theorem tendsto_exp_two_pi_I_mul_add_iff {x : ℝ} (y : ℂ) :
    Filter.Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * (x * (τ : ℂ) + y)))
      atImInfty (nhds 0) ↔ 0 < x := by
  have him : Filter.Tendsto (fun τ : ℍ ↦ τ.im) atImInfty Filter.atTop := by
    unfold atImInfty
    exact Filter.tendsto_comap
  have hre (τ : ℍ) : (2 * π * I * (x * (τ : ℂ) + y)).re =
      -(2 * π * x) * τ.im + -(2 * π * y.im) := by
    simp
    ring
  rw [Complex.tendsto_exp_nhds_zero_iff, funext hre]
  trans Filter.Tendsto (fun τ : ℍ ↦ -(2 * π * x) * τ.im) atImInfty Filter.atBot
  · exact ⟨fun h ↦ by simpa using Filter.tendsto_atBot_add_const_right _ (2 * π * y.im) h,
      Filter.tendsto_atBot_add_const_right _ _⟩
  rw [Filter.tendsto_const_mul_atBot_iff_neg him, neg_lt_zero]
  exact mul_pos_iff_of_pos_left Real.two_pi_pos

/-- For `x > 0` and `Im y ≥ 0`, the exponential `e^{2π i (x τ + y)}` has norm less than one on
the upper half-plane. -/
theorem norm_exp_two_pi_I_mul_add_lt_one {x : ℝ} (hx : 0 < x) {y : ℂ} (hy : 0 ≤ y.im)
    (τ : ℍ) : ‖cexp (2 * π * I * (x * (τ : ℂ) + y))‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one
    ⟨x * τ + y, by simpa using add_pos_of_pos_of_nonneg (mul_pos hx τ.im_pos) hy⟩

end TauCeti.UpperHalfPlane
