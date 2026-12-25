/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# The coefficients of a real-linear map of the plane

Every real-linear map of the plane is `z ↦ a z + b conj z`
(`TauCeti.exists_eq_wirtingerPartsCLM`). This file names the two coefficients of a map
`L : ℂ →ₗ[ℝ] ℂ` and reads them back from `z ↦ a z + b conj z`.

## Main definitions

* `LinearMap.complexCoeff L`, `LinearMap.conjCoeff L`: the coefficients
  `a = (L 1 - i L i) / 2` and `b = (L 1 + i L i) / 2` of `L`.

## Main statements

* `LinearMap.eq_wirtingerPartsCLM`: `L` is `z ↦ a z + b conj z` with `a = L.complexCoeff` and
  `b = L.conjCoeff`.
* `LinearMap.complexCoeff_eq_complexLinearPart`, `LinearMap.conjCoeff_eq_complexAntilinearPart`:
  the coefficients are the values at `1` of the complex-linear and complex-antilinear parts of `L`.
* `LinearMap.complexCoeff_wirtingerPartsCLM`, `LinearMap.conjCoeff_wirtingerPartsCLM`: the
  coefficients of `z ↦ a z + b conj z` are `a` and `b`, by `TauCeti.wirtingerPartsCLM_inj`.
* `LinearMap.complexCoeff_id`, `LinearMap.conjCoeff_id`: the identity has coefficients `1`, `0`.
* `LinearMap.mul_eq_wirtingerPartsCLM`, `LinearMap.complexCoeff_mul`, `LinearMap.conjCoeff_mul`:
  multiplication by `a` has coefficients `a` and `0`.
* `LinearMap.complexCoeff_comp`, `LinearMap.conjCoeff_comp`: the two coefficients of a
  composition of arbitrary real-linear maps of the plane.
* `LinearMap.conjCoeff_mul_comp_comp_mul`: the Beltrami equation under complex multiplication
  on the source and target, including at the zero derivative.
* `LinearMap.norm_conjCoeff_div_complexCoeff_mul_comp_comp_mul`: nonzero complex multipliers on the
  source and target preserve the norm of the coefficient ratio.
* `LinearMap.mul_mul_wirtingerPartsCLM_one`, `LinearMap.complexCoeff_mul_mul_wirtingerPartsCLM_one`,
  `LinearMap.conjCoeff_mul_mul_wirtingerPartsCLM_one`: `z ↦ a (z + μ conj z)` is
  `z ↦ a z + a μ conj z`, so its coefficients are `a` and `a μ`.
-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace LinearMap

open TauCeti

/-- The coefficient `a` of `L z = a z + b conj z`: the complex-linear part of `L`, evaluated at
`1`. -/
def complexCoeff (L : ℂ →ₗ[ℝ] ℂ) : ℂ :=
  (L 1 - I * L I) / 2

theorem complexCoeff_def (L : ℂ →ₗ[ℝ] ℂ) : L.complexCoeff = (L 1 - I * L I) / 2 :=
  (rfl)

/-- The complex coefficient of the identity of the plane is one. -/
@[simp]
theorem complexCoeff_id : (LinearMap.id : ℂ →ₗ[ℝ] ℂ).complexCoeff = 1 := by
  norm_num [complexCoeff_def]

/-- `complexCoeff L` is the value at `1` of the complex-linear part of `L`. -/
theorem complexCoeff_eq_complexLinearPart (L : ℂ →ₗ[ℝ] ℂ) :
    L.complexCoeff = (LinearMap.toContinuousLinearMap L).complexLinearPart 1 := by
  simp only [complexCoeff_def, ContinuousLinearMap.complexLinearPart_apply,
    coe_toContinuousLinearMap', smul_eq_mul, mul_one, Complex.real_smul]
  push_cast
  ring

/-- The coefficient `b` of `L z = a z + b conj z`: the complex-antilinear part of `L`, evaluated
at `1`. -/
def conjCoeff (L : ℂ →ₗ[ℝ] ℂ) : ℂ :=
  (L 1 + I * L I) / 2

theorem conjCoeff_def (L : ℂ →ₗ[ℝ] ℂ) : L.conjCoeff = (L 1 + I * L I) / 2 :=
  (rfl)

/-- The conjugate coefficient of the identity of the plane is zero. -/
@[simp]
theorem conjCoeff_id : (LinearMap.id : ℂ →ₗ[ℝ] ℂ).conjCoeff = 0 := by
  simp [conjCoeff_def]

/-- `conjCoeff L` is the value at `1` of the complex-antilinear part of `L`. -/
theorem conjCoeff_eq_complexAntilinearPart (L : ℂ →ₗ[ℝ] ℂ) :
    L.conjCoeff = (LinearMap.toContinuousLinearMap L).complexAntilinearPart 1 := by
  simp only [conjCoeff_def, ContinuousLinearMap.complexAntilinearPart_apply,
    coe_toContinuousLinearMap', smul_eq_mul, mul_one, Complex.real_smul]
  push_cast
  ring

/-- Every real-linear map of the plane is `z ↦ a z + b conj z`, with `a = complexCoeff L` and
`b = conjCoeff L`. -/
theorem eq_wirtingerPartsCLM (L : ℂ →ₗ[ℝ] ℂ) :
    L = wirtingerPartsCLM L.complexCoeff L.conjCoeff := by
  have h := fderiv_eq_wirtingerPartsCLM (LinearMap.toContinuousLinearMap L) 0
  rw [wirtingerDeriv_eq_complexLinearPart, conjWirtingerDeriv_eq_complexAntilinearPart,
    ContinuousLinearMap.fderiv, ← complexCoeff_eq_complexLinearPart,
    ← conjCoeff_eq_complexAntilinearPart] at h
  rw [← h, LinearMap.coe_toContinuousLinearMap]

/-- The coefficients of `z ↦ a z + b conj z` are `a` and `b`. -/
@[simp]
theorem complexCoeff_wirtingerPartsCLM (a b : ℂ) :
    (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ).complexCoeff = a :=
  (wirtingerPartsCLM_inj.1 (ContinuousLinearMap.coe_injective (eq_wirtingerPartsCLM _))).1.symm

@[simp]
theorem conjCoeff_wirtingerPartsCLM (a b : ℂ) :
    (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ).conjCoeff = b :=
  (wirtingerPartsCLM_inj.1 (ContinuousLinearMap.coe_injective (eq_wirtingerPartsCLM _))).2.symm

/-- Complex multiplication by `a` is the real-linear map with Wirtinger parts `a` and `0`. -/
theorem mul_eq_wirtingerPartsCLM (a : ℂ) :
    mul ℝ ℂ a = (wirtingerPartsCLM a 0 : ℂ →ₗ[ℝ] ℂ) := by
  ext z
  simp [wirtingerPartsCLM_apply, mul_comm]

/-- The complex coefficient of multiplication by `a` is `a`. -/
@[simp]
theorem complexCoeff_mul (a : ℂ) : (mul ℝ ℂ a).complexCoeff = a := by
  rw [mul_eq_wirtingerPartsCLM, complexCoeff_wirtingerPartsCLM]

/-- The conjugate coefficient of complex multiplication is zero. -/
@[simp]
theorem conjCoeff_mul (a : ℂ) : (mul ℝ ℂ a).conjCoeff = 0 := by
  rw [mul_eq_wirtingerPartsCLM, conjCoeff_wirtingerPartsCLM]

/-- The composition of two real-linear planar maps in terms of their two coefficients. -/
theorem comp_eq_wirtingerPartsCLM (L M : ℂ →ₗ[ℝ] ℂ) :
    L.comp M = wirtingerPartsCLM
      (L.complexCoeff * M.complexCoeff + L.conjCoeff * conj M.conjCoeff)
      (L.complexCoeff * M.conjCoeff + L.conjCoeff * conj M.complexCoeff) := by
  conv_lhs => rw [L.eq_wirtingerPartsCLM, M.eq_wirtingerPartsCLM]
  ext z
  simp only [comp_apply, ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply,
    smul_eq_mul, map_add, map_mul, conj_conj]
  ring

/-- The complex coefficient of a composition of real-linear planar maps. -/
@[simp]
theorem complexCoeff_comp (L M : ℂ →ₗ[ℝ] ℂ) :
    (L.comp M).complexCoeff =
      L.complexCoeff * M.complexCoeff + L.conjCoeff * conj M.conjCoeff := by
  rw [comp_eq_wirtingerPartsCLM, complexCoeff_wirtingerPartsCLM]

/-- The conjugate coefficient of a composition of real-linear planar maps. -/
@[simp]
theorem conjCoeff_comp (L M : ℂ →ₗ[ℝ] ℂ) :
    (L.comp M).conjCoeff =
      L.complexCoeff * M.conjCoeff + L.conjCoeff * conj M.complexCoeff := by
  rw [comp_eq_wirtingerPartsCLM, conjCoeff_wirtingerPartsCLM]

/-- `z ↦ c (a z + b conj z)` is `z ↦ c a z + c b conj z`. -/
theorem mul_mul_wirtingerPartsCLM (c a b : ℂ) :
    mul ℝ ℂ c * wirtingerPartsCLM a b = (wirtingerPartsCLM (c * a) (c * b) : ℂ →ₗ[ℝ] ℂ) := by
  rw [← smul_eq_mul c a, ← smul_eq_mul c b, wirtingerPartsCLM_smul,
    ContinuousLinearMap.toLinearMap_smul]
  exact LinearMap.ext fun z ↦ by
    rw [mul_apply_eq_comp, mul_apply', LinearMap.smul_apply, smul_eq_mul]

/-- `z ↦ a (z + μ conj z)` is `z ↦ a z + a μ conj z`. -/
theorem mul_mul_wirtingerPartsCLM_one (a μ : ℂ) :
    mul ℝ ℂ a * wirtingerPartsCLM 1 μ = (wirtingerPartsCLM a (a * μ) : ℂ →ₗ[ℝ] ℂ) := by
  rw [mul_mul_wirtingerPartsCLM, mul_one]

/-- The complex coefficient of `z ↦ a (z + μ conj z)` is `a`. -/
@[simp]
theorem complexCoeff_mul_mul_wirtingerPartsCLM_one (a μ : ℂ) :
    (mul ℝ ℂ a * wirtingerPartsCLM 1 μ).complexCoeff = a := by
  rw [mul_mul_wirtingerPartsCLM_one, complexCoeff_wirtingerPartsCLM]

/-- The conjugate coefficient of `z ↦ a (z + μ conj z)` is `a μ`. -/
@[simp]
theorem conjCoeff_mul_mul_wirtingerPartsCLM_one (a μ : ℂ) :
    (mul ℝ ℂ a * wirtingerPartsCLM 1 μ).conjCoeff = a * μ := by
  rw [mul_mul_wirtingerPartsCLM_one, conjCoeff_wirtingerPartsCLM]

/-- A Beltrami equation for a real-linear planar map transforms under complex
multiplication of its source and target by the source phase `conj a / a`. This
form of the equation also applies to the zero map. -/
theorem conjCoeff_mul_comp_comp_mul {F : ℂ →ₗ[ℝ] ℂ} {μ : ℂ}
    (hF : F.conjCoeff = μ * F.complexCoeff) (a b : ℂ) :
    ((mul ℝ ℂ b).comp (F.comp (mul ℝ ℂ a))).conjCoeff =
      (conj a / a * μ) * ((mul ℝ ℂ b).comp (F.comp (mul ℝ ℂ a))).complexCoeff := by
  have hmul (c : ℂ) : mul ℝ ℂ c = (TauCeti.wirtingerPartsCLM c 0 : ℂ →ₗ[ℝ] ℂ) := by
    ext z
    simp [TauCeti.wirtingerPartsCLM_apply, mul_comm]
  have hphase : conj a / a * a = conj a := by
    by_cases ha : a = 0
    · simp [ha]
    · exact div_mul_cancel₀ _ ha
  simp only [hmul, conjCoeff_comp, complexCoeff_comp, conjCoeff_wirtingerPartsCLM,
    complexCoeff_wirtingerPartsCLM, map_zero, zero_mul, mul_zero, add_zero, zero_add, hF]
  linear_combination -b * μ * F.complexCoeff * hphase

/-- Pre- and postcomposing a real-linear planar map with nonzero complex multiplications
preserves the norm of its coefficient ratio, including when the complex-linear coefficient is
zero. -/
theorem norm_conjCoeff_div_complexCoeff_mul_comp_comp_mul (A : ℂ →ₗ[ℝ] ℂ) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖((mul ℝ ℂ b).comp (A.comp (mul ℝ ℂ a))).conjCoeff /
      ((mul ℝ ℂ b).comp (A.comp (mul ℝ ℂ a))).complexCoeff‖ =
      ‖A.conjCoeff / A.complexCoeff‖ := by
  simp only [conjCoeff_comp, complexCoeff_comp, conjCoeff_mul, complexCoeff_mul,
    map_zero, zero_mul, mul_zero, zero_add, add_zero, norm_div, norm_mul, Complex.norm_conj]
  simpa only [mul_assoc, mul_comm ‖a‖] using
    mul_div_mul_left ‖A.conjCoeff‖ ‖A.complexCoeff‖
      (mul_ne_zero (norm_ne_zero_iff.2 hb) (norm_ne_zero_iff.2 ha))

end LinearMap
