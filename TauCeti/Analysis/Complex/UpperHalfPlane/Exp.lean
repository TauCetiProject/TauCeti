/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# The exponential `e^{2π i τ}` and the upper half-plane

Elementary facts about `q = e^{2π i τ}`, its square root `e^{π i τ}` and `e^{2π i (x τ + y)}`,
complementing `Mathlib.Analysis.Complex.UpperHalfPlane.Exp`. The identities and norm formulas
hold for every complex `τ`; the norm criteria single out the upper half-plane `0 < Im τ` as the
locus where `|q| < 1`, and the limit is taken as `Im τ → ∞` on the upper half-plane.

The norm criteria are the width-one (and, for `e^{π i τ}`, width-two) cases of the criteria
for the `q`-parameter of any positive width, Mathlib's `Function.Periodic.norm_qParam_lt_iff`
and `TauCeti.Periodic.norm_qParam_le_iff`. The algebraic identity
`qᵏ e^{2π i (x τ + y)} = e^{2π i ((k + x) τ + y)}` and the vanishing criterion for
`e^{2π i (x τ + y)} = 1` hold for arbitrary complex `τ` and are in
`TauCeti.Analysis.SpecialFunctions.Exp.Periodic`; the fact that `q` takes every value of the
punctured unit disc on the upper half-plane is `TauCeti.UpperHalfPlane.exists_qParam_eq_iff`.

## Main results

For every complex `τ`:

* `TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq`: `e^{2π i τ} = (e^{π i τ})²`.
* `TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul`: `|q| = e^{-2π Im τ}`.
* `TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul_add`: for real `x` and complex `y`,
  `‖e^{2π i (x τ + y)}‖ = e^{-2π Im y} |q|^x`.
* `TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul_add_ofReal`: for real `x` and `y`,
  `‖e^{2π i (x τ + y)}‖ = |q|^x`.
* `TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul_le_iff`: for real `t`, `|q| ≤ e^{-2π t}` iff
  `t ≤ Im τ`.
* `TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul_lt_one_iff`: `|q| < 1` iff `0 < Im τ`.
* `TauCeti.UpperHalfPlane.norm_exp_pi_I_mul_lt_one_iff`: `‖e^{π i τ}‖ < 1` iff `0 < Im τ`.
* `TauCeti.UpperHalfPlane.norm_one_sub_exp_two_pi_I_mul`: for real `y`,
  `|1 - e^{2π i y}| = |2 sin (π y)|`.
* `TauCeti.UpperHalfPlane.expTwoPiIMulHom`: the exponential `x ↦ e^{2π i x}` as a homomorphism
  from `ℂ` onto the units of `ℂ`, written additively (`surjective_expTwoPiIMulHom`).

On the upper half-plane:

* `TauCeti.UpperHalfPlane.tendsto_exp_two_pi_I_mul_add_iff`: for real `x` and a fixed complex
  shift `y`, `e^{2π i (x τ + y)} → 0` as `Im τ → ∞` iff `x > 0`.
-/

public section

open Complex
open UpperHalfPlane hiding I
open scoped Real

namespace TauCeti.UpperHalfPlane

/-- `q = e^{2π i τ}` is the square of `e^{π i τ}`. -/
theorem exp_two_pi_I_eq_exp_pi_I_sq (τ : ℂ) : cexp (2 * π * I * τ) = cexp (π * I * τ) ^ 2 := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- `|q| = e^{-2π Im τ}` for `q = e^{2π i τ}`. -/
theorem norm_exp_two_pi_I_mul (τ : ℂ) :
    ‖cexp (2 * π * I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
  simp [Complex.norm_exp]

/-- `‖e^{2π i (x τ + y)}‖ = e^{-2π Im y} |q|^x` for `q = e^{2π i τ}`, real `x` and complex `y`
and `τ`. -/
theorem norm_exp_two_pi_I_mul_add (x : ℝ) (y τ : ℂ) :
    ‖cexp (2 * π * I * (x * τ + y))‖ =
      Real.exp (-(2 * π * y.im)) * ‖cexp (2 * π * I * τ)‖ ^ x := by
  rw [Complex.norm_exp, norm_exp_two_pi_I_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  simp
  ring

/-- `‖e^{2π i (x τ + y)}‖ = |q|^x` for `q = e^{2π i τ}`, real `x` and `y` and complex `τ`. -/
theorem norm_exp_two_pi_I_mul_add_ofReal (x y : ℝ) (τ : ℂ) :
    ‖cexp (2 * π * I * (x * τ + y))‖ = ‖cexp (2 * π * I * τ)‖ ^ x := by
  simp [norm_exp_two_pi_I_mul_add]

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

/-- `|q| ≤ e^{-2π t}` for `q = e^{2π i τ}` exactly when `t ≤ Im τ`: the width-one case of
`TauCeti.Periodic.norm_qParam_le_iff`. -/
@[simp]
theorem norm_exp_two_pi_I_mul_le_iff {t : ℝ} {τ : ℂ} :
    ‖cexp (2 * π * I * τ)‖ ≤ Real.exp (-(2 * π * t)) ↔ t ≤ τ.im := by
  simpa [Function.Periodic.qParam] using TauCeti.Periodic.norm_qParam_le_iff one_pos t τ

/-- The nome `q = e^{2π i τ}` has norm less than `1` exactly on the upper half-plane: the
width-one case of `Function.Periodic.norm_qParam_lt_iff`. -/
@[simp]
theorem norm_exp_two_pi_I_mul_lt_one_iff {τ : ℂ} :
    ‖cexp (2 * π * I * τ)‖ < 1 ↔ 0 < τ.im := by
  simpa [Function.Periodic.qParam] using Function.Periodic.norm_qParam_lt_iff one_pos 0 τ

/-- `|1 - e^{2π i y}| = |2 sin (π y)|` for real `y`. -/
theorem norm_one_sub_exp_two_pi_I_mul (y : ℝ) :
    ‖1 - cexp (2 * π * I * y)‖ = |2 * Real.sin (π * y)| := by
  rw [norm_sub_rev, show 2 * π * I * y = I * ((2 * π * y : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  ring_nf

/-- The square root `e^{π i τ}` of `q = e^{2π i τ}` has norm less than one exactly on the upper
half-plane: the width-two case of `Function.Periodic.norm_qParam_lt_iff`. -/
@[simp]
theorem norm_exp_pi_I_mul_lt_one_iff {τ : ℂ} : ‖cexp (π * I * τ)‖ < 1 ↔ 0 < τ.im := by
  simpa [TauCeti.Periodic.exp_pi_mul_I_mul_eq_qParam_two] using
    Function.Periodic.norm_qParam_lt_iff two_pos 0 τ

/-- The exponential `x ↦ e^{2π i x}` as a homomorphism from `ℂ` to the units of `ℂ`, written
additively. -/
noncomputable def expTwoPiIMulHom : ℂ →+ Additive ℂˣ :=
  Complex.expMonoidHom.toHomUnits.toAdditiveLeft.comp (AddMonoidHom.mulLeft (2 * π * I))

/-- `TauCeti.UpperHalfPlane.expTwoPiIMulHom` sends `x` to `e^{2π i x}`. -/
@[simp]
theorem expTwoPiIMulHom_apply (x : ℂ) :
    expTwoPiIMulHom x = .ofMul (Units.mk0 (cexp (2 * π * I * x)) (Complex.exp_ne_zero _)) :=
  Units.ext rfl

/-- Every unit of `ℂ` is `e^{2π i x}` for some `x`, namely `x = log t / (2π i)` (Mathlib's
`Function.Periodic.invQParam`). -/
theorem surjective_expTwoPiIMulHom : Function.Surjective expTwoPiIMulHom := by
  intro t
  refine ⟨Function.Periodic.invQParam 1 (t.toMul : ℂ), ?_⟩
  rw [expTwoPiIMulHom_apply, ← ofMul_toMul t]
  congr 1
  ext
  simpa [Function.Periodic.qParam] using
    Function.Periodic.qParam_right_inv one_ne_zero t.toMul.ne_zero

end TauCeti.UpperHalfPlane
