/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty

/-!
# The exponential `e^{2π i τ}` on the upper half-plane

Elementary facts about `q = e^{2π i τ}`, its square root `e^{π i τ}` and `e^{2π i (x τ + y)}`
for `τ` in the upper half-plane, complementing `Mathlib.Analysis.Complex.UpperHalfPlane.Exp`.

## Main results

* `TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq`: `e^{2π i τ} = (e^{π i τ})²`.
* `TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul`: `|q| = e^{-2π Im τ}`.
* `TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul_add`: `‖e^{2π i (x τ + y)}‖ = |q|^x`.
* `TauCeti.UpperHalfPlane.tendsto_exp_two_pi_I_mul_add_iff`: for real `x`,
  `e^{2π i (x τ + y)} → 0` as `Im τ → ∞` iff `x > 0`.
* `TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul_le_iff`: `|q| ≤ e^{-2π t}` iff `t ≤ Im τ`.
* `TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul_lt_one_iff`: `|q| < 1` iff `0 < Im τ`.
* `TauCeti.UpperHalfPlane.exists_cexp_two_pi_I_mul_eq_iff`: `q` is `e^{2π i τ}` for some `τ` in
  the upper half-plane iff `q ≠ 0` and `|q| < 1`.
* `TauCeti.UpperHalfPlane.norm_one_sub_exp_two_pi_I_mul`: `|1 - e^{2π i y}| = |2 sin (π y)|`.
* `TauCeti.UpperHalfPlane.norm_exp_pi_I_mul_lt_one_iff`: `‖e^{π i τ}‖ < 1` iff `0 < Im τ`.
* `TauCeti.UpperHalfPlane.one_sub_exp_two_pi_I_mul_add_eq_zero_iff`: for real `x`, `y` and
  `Im τ ≠ 0`, `1 - e^{2π i (x τ + y)} = 0` iff `x = 0` and `y ∈ ℤ`.
* `TauCeti.UpperHalfPlane.exp_two_pi_I_zpow_mul_exp`:
  `qᵏ e^{2π i (x τ + y)} = e^{2π i ((k + x) τ + y)}` for `k ∈ ℤ`.
* `TauCeti.UpperHalfPlane.expTwoPiIMulHom`: the exponential `x ↦ e^{2π i x}` as a homomorphism
  from `ℂ` onto the units of `ℂ`, written additively (`surjective_expTwoPiIMulHom`).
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

/-- `‖e^{2π i (x τ + y)}‖ = |q|^x` for `q = e^{2π i τ}`. -/
theorem norm_exp_two_pi_I_mul_add (x y : ℝ) (τ : ℂ) :
    ‖cexp (2 * π * I * (x * τ + y))‖ = ‖cexp (2 * π * I * τ)‖ ^ x := by
  rw [Complex.norm_exp, norm_exp_two_pi_I_mul, ← Real.exp_mul]
  congr 1
  simp
  ring

/-- For real `x` and complex `y`, `e^{2π i (x τ + y)}` tends to zero as `Im τ → ∞` (with no
restriction on `Re τ`) exactly when `x > 0`. -/
theorem tendsto_exp_two_pi_I_mul_add_iff {x : ℝ} (y : ℂ) :
    Filter.Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * (x * (τ : ℂ) + y)))
      atImInfty (nhds 0) ↔ 0 < x := by
  have hnorm (τ : ℍ) : ‖cexp (2 * π * I * (x * (τ : ℂ) + y))‖ =
      Real.exp (-(2 * π * y.im)) * Real.exp (-(2 * π * x) * τ.im) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp
    ring
  rw [tendsto_zero_iff_norm_tendsto_zero, funext hnorm]
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · by_contra! hx
    refine (Real.exp_pos (-(2 * π * y.im))).not_ge (ge_of_tendsto' h fun τ ↦ ?_)
    exact le_mul_of_one_le_right (Real.exp_pos _).le <| Real.one_le_exp <|
      mul_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hx)) τ.im_pos.le
  · have him : Filter.Tendsto (fun τ : ℍ ↦ τ.im) atImInfty Filter.atTop := Filter.tendsto_comap
    simpa using (Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg
      (neg_neg_of_pos (by positivity : 0 < 2 * π * x)))).const_mul (Real.exp (-(2 * π * y.im)))

/-- `|q| ≤ e^{-2π t}` for `q = e^{2π i τ}` exactly when `t ≤ Im τ`. -/
theorem norm_exp_two_pi_I_mul_le_iff {t : ℝ} {τ : ℂ} :
    ‖cexp (2 * π * I * τ)‖ ≤ Real.exp (-(2 * π * t)) ↔ t ≤ τ.im := by
  rw [norm_exp_two_pi_I_mul, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_iff_of_pos_left Real.two_pi_pos

/-- The nome `q = e^{2π i τ}` has norm less than `1` exactly on the upper half-plane. -/
theorem norm_exp_two_pi_I_mul_lt_one_iff {τ : ℂ} :
    ‖cexp (2 * π * I * τ)‖ < 1 ↔ 0 < τ.im := by
  rw [norm_exp_two_pi_I_mul, Real.exp_lt_one_iff, neg_lt_zero]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- `|1 - e^{2π i y}| = |2 sin (π y)|` for real `y`. -/
theorem norm_one_sub_exp_two_pi_I_mul (y : ℝ) :
    ‖1 - cexp (2 * π * I * y)‖ = |2 * Real.sin (π * y)| := by
  rw [norm_sub_rev, show 2 * π * I * y = I * ((2 * π * y : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  ring_nf

/-- The square root `e^{π i τ}` of `q = e^{2π i τ}` has norm less than one exactly on the upper
half-plane. -/
theorem norm_exp_pi_I_mul_lt_one_iff {τ : ℂ} : ‖cexp (π * I * τ)‖ < 1 ↔ 0 < τ.im := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simp [Real.pi_pos]

/-- `q` is `e^{2π i τ}` for some `τ` in the upper half-plane exactly when `q ≠ 0` and `|q| < 1`;
one can take `τ = log q / (2π i)` (Mathlib's `Function.Periodic.invQParam`). -/
theorem exists_cexp_two_pi_I_mul_eq_iff {q : ℂ} :
    (∃ τ : ℍ, cexp (2 * π * I * τ) = q) ↔ q ≠ 0 ∧ ‖q‖ < 1 := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ hτ ▸ ⟨Complex.exp_ne_zero _, norm_exp_two_pi_I_lt_one τ⟩,
    fun ⟨hq₀, hq⟩ ↦ ⟨⟨_, Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq₀⟩, ?_⟩⟩
  simpa [Function.Periodic.qParam] using Function.Periodic.qParam_right_inv one_ne_zero hq₀

/-- For real `x`, `y` and `Im τ ≠ 0`, `1 - e^{2π i (x τ + y)}` vanishes exactly when `x = 0` and
`y` is an integer. -/
theorem one_sub_exp_two_pi_I_mul_add_eq_zero_iff {x y : ℝ} {τ : ℂ} (hτ : τ.im ≠ 0) :
    1 - cexp (2 * π * I * (x * τ + y)) = 0 ↔ x = 0 ∧ ∃ k : ℤ, y = k := by
  rw [sub_eq_zero, eq_comm, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hx, k, hy⟩ ↦ ⟨k, by simp [hx, hy, mul_comm]⟩⟩
  have hk' : (x : ℂ) * τ + y = k := mul_left_cancel₀ two_pi_I_ne_zero (by rw [hk]; ring)
  have hx : x = 0 := by simpa [hτ] using congrArg Complex.im hk'
  exact ⟨hx, k, by simpa [hx] using congrArg Complex.re hk'⟩

/-- `qᵏ e^{2π i (x τ + y)} = e^{2π i ((k + x) τ + y)}` for `q = e^{2π i τ}` and `k ∈ ℤ`. -/
theorem exp_two_pi_I_zpow_mul_exp (k : ℤ) (x y τ : ℂ) :
    cexp (2 * π * I * τ) ^ k * cexp (2 * π * I * (x * τ + y)) =
      cexp (2 * π * I * ((k + x) * τ + y)) := by
  rw [← Complex.exp_intCast_mul, ← Complex.exp_add]
  ring_nf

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
