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
* `LinearMap.mul_mul_wirtingerPartsCLM_one`, `LinearMap.complexCoeff_mul_mul_wirtingerPartsCLM_one`,
  `LinearMap.conjCoeff_mul_mul_wirtingerPartsCLM_one`: `z ↦ a (z + μ conj z)` is
  `z ↦ a z + a μ conj z`, so its coefficients are `a` and `a μ`.
-/

public section

noncomputable section

open Complex

namespace LinearMap

open TauCeti

/-- The coefficient `a` of `L z = a z + b conj z`: the complex-linear part of `L`, evaluated at
`1`. -/
def complexCoeff (L : ℂ →ₗ[ℝ] ℂ) : ℂ :=
  (L 1 - I * L I) / 2

theorem complexCoeff_def (L : ℂ →ₗ[ℝ] ℂ) : L.complexCoeff = (L 1 - I * L I) / 2 :=
  (rfl)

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
  obtain ⟨a, b, h⟩ := exists_eq_wirtingerPartsCLM (LinearMap.toContinuousLinearMap L)
  rw [← LinearMap.coe_toContinuousLinearMap L, h, complexCoeff_def, conjCoeff_def]
  congr 2
  · simp only [ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply, smul_eq_mul, one_mul,
      map_one, conj_I, neg_mul]
    linear_combination ((a - b) / 2) * I_sq
  · simp only [ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply, smul_eq_mul, one_mul,
      map_one, conj_I, neg_mul]
    linear_combination (-(a - b) / 2) * I_sq

/-- The coefficients of `z ↦ a z + b conj z` are `a` and `b`. -/
@[simp]
theorem complexCoeff_wirtingerPartsCLM (a b : ℂ) :
    (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ).complexCoeff = a :=
  (wirtingerPartsCLM_inj.1 (ContinuousLinearMap.coe_injective (eq_wirtingerPartsCLM _))).1.symm

@[simp]
theorem conjCoeff_wirtingerPartsCLM (a b : ℂ) :
    (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ).conjCoeff = b :=
  (wirtingerPartsCLM_inj.1 (ContinuousLinearMap.coe_injective (eq_wirtingerPartsCLM _))).2.symm

/-- `z ↦ c (a z + b conj z)` is `z ↦ c a z + c b conj z`. -/
theorem mul_mul_wirtingerPartsCLM (c a b : ℂ) :
    mul ℝ ℂ c * wirtingerPartsCLM a b = (wirtingerPartsCLM (c * a) (c * b) : ℂ →ₗ[ℝ] ℂ) := by
  refine LinearMap.ext fun z ↦ ?_
  simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply,
    LinearMap.mul_apply', smul_eq_mul]
  ring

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

end LinearMap
