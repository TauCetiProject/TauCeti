/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Analysis.Variational.AllenCahn.SurfaceTension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The planar Allen–Cahn transition

In the coordinate normal to the interface, the hyperbolic tangent profile solves
the quartic Allen–Cahn equation. Its two energy densities coincide, and the
surface-tension normalization gives unit mass across the interface.
-/

public section

open MeasureTheory

namespace TauCeti.AllenCahn

/-- The quartic transition profile at scale ε, centered at the origin. -/
noncomputable def profile (ε x : ℝ) : ℝ :=
  Real.tanh (x / (Real.sqrt 2 * ε))

/-- Evaluation of the transition at a normal coordinate. -/
theorem profile_apply (ε x : ℝ) : profile ε x = Real.tanh (x / (Real.sqrt 2 * ε)) := (rfl)

@[simp] theorem profile_zero (ε : ℝ) : profile ε 0 = 0 := by simp [profile_apply]

@[simp] theorem zero_profile : profile 0 = 0 := by ext; simp [profile_apply]

/-- First-order equation for the transition profile. -/
theorem hasDerivAt_profile (ε x : ℝ) :
    HasDerivAt (profile ε) ((1 - profile ε x ^ 2) / (Real.sqrt 2 * ε)) x := by
  unfold profile
  rw [Real.one_sub_tanh_sq, div_eq_mul_one_div (1 / _)]
  exact (Real.hasDerivAt_tanh _).comp x ((hasDerivAt_id' x).div_const _)

/-- The derivative as a function of the transition profile. -/
@[simp] theorem deriv_profile (ε : ℝ) :
    deriv (profile ε) = fun x ↦ (1 - profile ε x ^ 2) / (Real.sqrt 2 * ε) :=
  funext fun x ↦ (hasDerivAt_profile ε x).deriv

/-- The kinetic and potential terms of the Allen–Cahn energy agree pointwise. -/
theorem profile_equipartition (ε x : ℝ) :
    ε * deriv (profile ε) x ^ 2 / 2 = intervalBasePotential 1 (profile ε x) / ε := by
  rw [deriv_profile, intervalBasePotential_apply, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  by_cases h : ε = 0
  · simp [h]
  field_simp
  ring

/-- The transition solves the stationary quartic Allen–Cahn equation on the line. -/
theorem profile_stationary (ε x : ℝ) :
    -(ε ^ 2) * deriv (deriv (profile ε)) x +
      deriv (intervalBasePotential 1) (profile ε x) = 0 := by
  rw [deriv_profile,
    ((((hasDerivAt_profile ε x).fun_pow 2).const_sub 1).div_const (Real.sqrt 2 * ε)).deriv,
    deriv_intervalBasePotential]
  by_cases h : ε = 0
  · simp [h]
  field_simp
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- At nonzero scale each value strictly between the wells occurs exactly once. -/
theorem bijOn_profile {ε : ℝ} (hε : ε ≠ 0) :
    Set.BijOn (profile ε) Set.univ (Set.Ioo (-1) 1) :=
  Real.tanh_bijOn.comp (Set.bijOn_univ.mpr
    (Equiv.divRight₀ (Real.sqrt 2 * ε) (by positivity)).bijective)

/-- The profile traverses precisely the open interval between the wells. -/
theorem range_profile {ε : ℝ} (hε : ε ≠ 0) :
    Set.range (profile ε) = Set.Ioo (-1) 1 := by
  rw [← Set.image_univ, (bijOn_profile hε).image_eq]

/-- Integrating the weight across either orientation of the transition recovers
the full surface tension. The change of variables works for any potential. -/
theorem integral_profile_weight {ε : ℝ} (hε : ε ≠ 0) (W : ℝ → ℝ) :
    (∫ x, |deriv (profile ε) x| * Real.sqrt (2 * W (profile ε x))) = surfaceTension W := by
  have hd (x : ℝ) : HasDerivAt (profile ε) (deriv (profile ε) x) x :=
    (hasDerivAt_profile ε x).differentiableAt.hasDerivAt
  rw [surfaceTension_def,
    TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← (bijOn_profile hε).image_eq,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (hd x).hasDerivWithinAt) (bijOn_profile hε).injOn, setIntegral_univ]
  simp only [smul_eq_mul]

/-- With the full quartic surface tension as divisor, the planar layer has
multiplicity one in the normal direction. -/
theorem integral_normalized_profile_weight {ε : ℝ} (hε : ε ≠ 0) :
    (∫ x, (surfaceTension (intervalBasePotential 1))⁻¹ *
      (|deriv (profile ε) x| * Real.sqrt (2 * intervalBasePotential 1 (profile ε x)))) = 1 := by
  rw [integral_const_mul, integral_profile_weight hε, inv_mul_cancel₀]
  rw [surfaceTension_intervalBasePotential]
  positivity

end TauCeti.AllenCahn
