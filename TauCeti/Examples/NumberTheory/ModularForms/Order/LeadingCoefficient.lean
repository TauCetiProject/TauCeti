/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.Order.Radial

/-!
# Checks: normalised cusp orders, leading coefficients and radial growth

At width `3`, with `q = exp (2 π i τ / 3)`:

* `7 q² + 3 q³` has order `2 / 3` and leading coefficient `7`. At width `6` its first index is `4`,
  and the order `4 / 6` is the same.
* Precomposing with `T` changes the leading coefficient to `7 exp (4 π i / 3)`, so the leading
  coefficient depends on the matrix chosen for the cusp, while the order does not.
* Adding `-7 q² + 2 q³` cancels the leading term: the sum `5 q³` has order `1` and leading
  coefficient `5`.
* `q⁻¹` has order `-1 / 3`, and the constant `1` has order `0`.

The modular invariant `j` has order `-1` and leading coefficient `1`. The matrix
`σ = [2, 1; 5, 3]` sends `∞` to `2 / 5`, and the pole there makes `j (2 / 5 + i y)` grow like
`exp (2 π / (25 y))`, with phase `exp (2 π i · 3 / 5)`: the scale is governed by the lower-left
entry `5`. At the cusp `0 = S ∞` the growth is `exp (2 π / y)`.
-/

public section

open UpperHalfPlane Filter Function Asymptotics Complex Topology
open TauCeti.UpperHalfPlane TauCeti.ModularForm
open scoped Real MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti.Examples

/-- The leading term of `q ^ n u(q)` at width `3`. -/
private theorem tendsto_qParam_three {u : ℂ → ℂ} (hu : ContinuousAt u 0) (n : ℤ) :
    Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * (n / (3 : ℝ) : ℝ) * τ)) *
      (𝕢 3 τ ^ n * u (𝕢 3 τ))) atImInfty (𝓝 (u 0)) := by
  refine (hu.tendsto.comp (qParam_tendsto_atImInfty (h := 3) (by norm_num))).congr fun τ ↦ ?_
  rw [cexp_neg_two_pi_I_div_mul, zpow_neg,
    inv_mul_cancel_left₀ (zpow_ne_zero n (Periodic.qParam_ne_zero _)), comp_apply]

/-- The germ `7 q² + 3 q³` at width `3`. -/
private noncomputable def germ (τ : ℍ) : ℂ := 7 * 𝕢 3 τ ^ 2 + 3 * 𝕢 3 τ ^ 3

private theorem tendsto_germ :
    Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * ((2 : ℤ) / (3 : ℝ) : ℝ) * τ)) * germ τ) atImInfty
      (𝓝 7) := by
  have h := tendsto_qParam_three (u := fun q ↦ 7 + 3 * q) (by fun_prop) 2
  simp only [mul_zero, add_zero] at h
  exact h.congr fun τ ↦ by rw [germ]; norm_cast; ring

private theorem orderAtInfty_germ : orderAtInfty germ = ((2 / 3 : ℝ) : EReal) := by
  simpa using orderAtInfty_eq_of_tendsto_cexp_mul (by norm_num) tendsto_germ

private theorem leadingCoeffAtInfty_germ : leadingCoeffAtInfty germ = 7 :=
  leadingCoeffAtInfty_eq_of_tendsto_cexp_mul (by norm_num) tendsto_germ

private theorem periodic_germ : Periodic (germ ∘ ofComplex) (3 : ℝ) := fun z ↦ by
  have h := periodic_qParam_comp_ofComplex (h := 3) z
  simp only [comp_apply] at h ⊢
  rw [germ, germ, h]

private theorem meromorphicAt_germ : MeromorphicAt (cuspFunction 3 germ) 0 := by
  have hq := (analyticAt_cuspFunction_qParam 3).meromorphicAt
  exact meromorphicAt_cuspFunction_add
    (meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const 7)
      (meromorphicAt_cuspFunction_pow hq 2))
    (meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const 3)
      (meromorphicAt_cuspFunction_pow hq 3))

/-- At width `6` the first index of the same germ is `4`. -/
example : meromorphicOrderAt (cuspFunction 6 germ) 0 = (4 : ℤ) := by
  have h6 : ((2 : ℕ+) : ℕ) * (3 : ℝ) = 6 := by norm_num
  rw [← orderAtInfty_eq_coe_div_iff (by norm_num)
    (h6 ▸ by simpa using periodic_germ.nat_mul 2)
    (h6 ▸ meromorphicAt_cuspFunction_pnat_mul (by norm_num) periodic_germ meromorphicAt_germ 2),
    orderAtInfty_germ]
  norm_num

/-- Precomposing with `T` changes the leading coefficient, but not the order. -/
example : leadingCoeffAtInfty (fun τ ↦ germ (ModularGroup.T • τ)) =
      7 * cexp (2 * π * I * (2 / 3)) ∧
    orderAtInfty (fun τ ↦ germ (ModularGroup.T • τ)) = orderAtInfty germ := by
  constructor
  · have h := leadingCoeffAtInfty_comp_smul_mul_T_zpow germ 1 1
    simp only [one_mul, zpow_one, one_smul, leadingCoeffAtInfty_germ, orderAtInfty_germ,
      EReal.toReal_coe] at h
    rw [h, mul_comm]
    push_cast
    ring_nf
  · simpa using orderAtInfty_comp_smul_mul_T_zpow germ 1 1

/-- Cancellation raises the order: `(7 q² + 3 q³) + (-7 q² + 2 q³) = 5 q³`. -/
example :
    let g := germ + fun τ : ℍ ↦ -(7 * 𝕢 3 τ ^ 2) + 2 * 𝕢 3 τ ^ 3
    orderAtInfty g = 1 ∧ leadingCoeffAtInfty g = 5 := by
  intro g
  have h : Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * (1 : ℝ) * τ)) * g τ) atImInfty (𝓝 5) := by
    have h := tendsto_qParam_three (u := fun _ ↦ 5) continuousAt_const 3
    simp only [Int.cast_ofNat, div_self (three_ne_zero (α := ℝ))] at h
    exact h.congr fun τ ↦ by
      simp only [g, germ, Pi.add_apply]; norm_cast; ring
  exact ⟨orderAtInfty_eq_of_tendsto_cexp_mul (by norm_num) h,
    leadingCoeffAtInfty_eq_of_tendsto_cexp_mul (by norm_num) h⟩

/-- `q⁻¹` has order `-1 / 3`: the sign distinguishes poles from zeros. -/
example : orderAtInfty (fun τ : ℍ ↦ (𝕢 3 τ)⁻¹) = ((-1 / 3 : ℝ) : EReal) := by
  have h := tendsto_qParam_three (u := fun _ ↦ 1) continuousAt_const (-1)
  simpa using orderAtInfty_eq_of_tendsto_cexp_mul one_ne_zero h

/-- A nonzero constant has order `0`. -/
example : orderAtInfty (fun _ : ℍ ↦ (1 : ℂ)) = 0 :=
  orderAtInfty_eq_of_tendsto_cexp_mul (v := 0) (one_ne_zero (α := ℂ)) (by simp)

/-! ### The modular invariant -/

private theorem tendsto_j :
    Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * (-1 : ℝ) * τ)) * j τ) atImInfty (𝓝 1) :=
  tendsto_qParam_mul_j_atImInfty.congr fun τ ↦ by simp [Periodic.qParam]

/-- The modular invariant has order `-1` at infinity. -/
theorem orderAtInfty_j : orderAtInfty j = ((-1 : ℝ) : EReal) :=
  orderAtInfty_eq_of_tendsto_cexp_mul one_ne_zero tendsto_j

/-- The modular invariant has leading coefficient `1` at `i∞`. -/
theorem leadingCoeffAtInfty_j : leadingCoeffAtInfty j = 1 :=
  leadingCoeffAtInfty_eq_of_tendsto_cexp_mul one_ne_zero tendsto_j

private theorem periodic_j_comp_smul (σ : SL(2, ℤ)) :
    Periodic ((fun τ ↦ j (σ • τ)) ∘ ofComplex) (1 : ℝ) := by
  simpa only [j_smul_SL2Z, ofReal_one] using periodic_j_comp_ofComplex

/-- The growth of `j` at the cusp `2 / 5`, with its phase `exp (2 π i · 3 / 5)`. -/
example :
    (fun y : ℝ ↦ (Real.exp (-(2 * π / (25 * y))) : ℂ) * j (ofComplex ((2 / 5 : ℝ) + y * I)) -
      cexp (2 * π * I * (3 / 5))) =O[𝓝[>] 0] fun y ↦ Real.exp (-(2 * π / (25 * y))) := by
  let σ : SL(2, ℤ) := ⟨!![2, 1; 5, 3], by simp⟩
  have h := isBigO_exp_mul_radial_sub (f := j) (σ := σ) (h := 1) (by simp [σ]) one_pos
    (periodic_j_comp_smul _) (by simpa only [j_smul_SL2Z] using meromorphicAt_cuspFunction_j)
  simp only [j_smul_SL2Z, orderAtInfty_j, leadingCoeffAtInfty_j, EReal.toReal_coe] at h
  norm_num [σ, neg_div] at h ⊢
  exact h

/-- At the cusp `0 = S ∞`, the simple pole of `j` gives growth `exp (2 π / y)`. -/
example : (fun y : ℝ ↦ j (ofComplex (y * I))) =Θ[𝓝[>] 0] fun y ↦ Real.exp (2 * π / y) := by
  have h := isTheta_radial (f := j) (σ := ModularGroup.S) (h := 1) (by simp) one_pos
    (periodic_j_comp_smul _) (by simpa only [j_smul_SL2Z] using meromorphicAt_cuspFunction_j)
    (by simp only [j_smul_SL2Z, orderAtInfty_j]; exact EReal.coe_ne_top _)
  simpa [j_smul_SL2Z, orderAtInfty_j, neg_div] using h

end TauCeti.Examples
