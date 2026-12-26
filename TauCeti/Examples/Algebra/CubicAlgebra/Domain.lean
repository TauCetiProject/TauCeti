/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import TauCeti.Algebra.CubicAlgebra.Domain
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Cubic.BinaryForm

/-!
# Checks for the domain and field criteria for cubic algebras

* For `f = y (x² + y²)`, the leading coefficient vanishes, so `ωθ = 0` and the cubic algebra is
  not a domain.
* For `f = x³ - 2 y³`, the form has no nonzero integral zero, because the `2`-adic valuations of
  `x³` and `2 y³` differ modulo `3`. Hence `ℤ(f)`, which is `ℤ[2^{1/3}]`, is an integral domain,
  and the cubic algebra of `f` over `ℚ` is the field `ℚ(2^{1/3})`.
* The cubic algebra of the zero form is not a domain.
-/

public section

namespace TauCeti.CubicAlgebraDomainChecks

open Cubic Cubic.CubicAlgebra

/-- The form `y (x² + y²)`. -/
abbrev reducibleForm (R : Type*) [CommRing R] : Cubic R := ⟨0, 1, 0, 1⟩

/-- For `f = y (x² + y²)`, the product `ωθ = -ad` vanishes. -/
theorem omega_mul_theta_reducibleForm (R : Type*) [CommRing R] :
    ω (reducibleForm R) * θ (reducibleForm R) = 0 := by
  simp [omega_mul_theta]

/-- The cubic algebra of `y (x² + y²)` over `ℤ` is not a domain. -/
theorem not_isDomain_reducibleForm : ¬ IsDomain (reducibleForm ℤ).CubicAlgebra := fun h ↦
  isDomain_iff_forall_eval_ne_zero.mp h ![1, 0] (by simp) (by simp [eval_homogenize_toPoly])

/-- The form `x³ - 2 y³`. -/
abbrev cubeRootTwoForm (R : Type*) [CommRing R] : Cubic R := ⟨1, 0, 0, -2⟩

/-- `x³ = 2 y³` has no integral solution other than `(0, 0)`. -/
theorem eq_zero_of_pow_three_eq_two_mul_pow_three {x y : ℤ} (h : x ^ 3 = 2 * y ^ 3) :
    x = 0 ∧ y = 0 := by
  by_contra hxy
  have hy : y ≠ 0 := fun hy ↦ hxy ⟨by simpa [hy] using h, hy⟩
  have hq : (x : ℚ) ^ 3 = 2 * (y : ℚ) ^ 3 := by exact_mod_cast h
  have hv := congr_arg (padicValRat 2) hq
  rw [padicValRat.mul (by norm_num) (by positivity), padicValRat.pow, padicValRat.pow,
    show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by norm_num)] at hv
  omega

/-- The cubic ring of `x³ - 2 y³`, which is `ℤ[2^{1/3}]`, is an integral domain. -/
theorem isDomain_cubeRootTwoForm : IsDomain (cubeRootTwoForm ℤ).CubicAlgebra := by
  rw [isDomain_iff_forall_eval_ne_zero]
  intro v hv h
  rw [eval_homogenize_toPoly] at h
  obtain ⟨h0, h1⟩ := eq_zero_of_pow_three_eq_two_mul_pow_three (x := v 0) (y := v 1) (by
    simp at h; linear_combination h)
  exact hv (by ext i; fin_cases i <;> simp [h0, h1])

/-- The cubic algebra of `x³ - 2 y³` over `ℚ`, which is `ℚ(2^{1/3})`, is a field. -/
theorem isField_cubeRootTwoForm : IsField (cubeRootTwoForm ℚ).CubicAlgebra := by
  have hmap : (cubeRootTwoForm ℤ).map (algebraMap ℤ ℚ) = cubeRootTwoForm ℚ := by simp [map_mk]
  rw [← hmap]
  exact isField_map_iff_isDomain.mpr isDomain_cubeRootTwoForm

/-- The cubic algebra of the zero form is not a domain. -/
theorem not_isDomain_zero : ¬ IsDomain (0 : Cubic ℤ).CubicAlgebra := fun h ↦
  isDomain_iff_forall_eval_ne_zero.mp h ![1, 0] (by simp) (by simp [Cubic.zero])

end TauCeti.CubicAlgebraDomainChecks
