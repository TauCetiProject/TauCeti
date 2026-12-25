/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.DegreeDecomposition
public import TauCeti.RingTheory.PolynomialLaw.Power
public import Mathlib.Algebra.Field.Rat

/-!
# Examples: the degree decomposition of a multiplicative polynomial law

* The `d`-th power law has the single scalar coefficient `1` in degree `d`; for `d = 0` this is
  the constant law `1`, homogeneous of degree `0`.
* Over `R = ℚ × ℚ`, with `e₁ = (1, 0)` and `e₂ = (0, 1)`, the law `x ↦ e₁ x + e₂ x²` on `R` is
  multiplicative. Its scalar coefficients are `e₁` in degree `1` and `e₂` in degree `2`, so it is
  homogeneous of no single degree, while its components with values in `ℚ × 0` and `0 × ℚ` are
  homogeneous of degrees `1` and `2`.
-/

public noncomputable section

open PolynomialLaw

namespace TauCeti.Examples.DegreeDecomposition

-- The power laws have a single scalar coefficient.
example (d : ℕ) : (power ℤ ℤ d).scalarCoeff = Finsupp.single d 1 := by
  rw [(isHomogeneousOfDegree_power d).scalarCoeff_eq, ground_power, one_pow]

-- The constant law `1` is homogeneous of degree `0`.
example : (power ℚ ℚ 0).IsHomogeneousOfDegree 0 :=
  (isMultiplicative_power ℚ ℚ 0).isHomogeneousOfDegree_iff_scalarCoeff_eq_one.2 <| by
    rw [(isHomogeneousOfDegree_power 0).scalarCoeff_eq, ground_power, pow_zero,
      Finsupp.single_eq_same]

/-- The idempotent `(1, 0)` of `ℚ × ℚ`. -/
abbrev e₁ : ℚ × ℚ := (1, 0)

/-- The idempotent `(0, 1)` of `ℚ × ℚ`. -/
abbrev e₂ : ℚ × ℚ := (0, 1)

/-- The law `x ↦ e₁ x + e₂ x²` on `ℚ × ℚ`: the identity on the first factor and the square on the
second. -/
abbrev law : (ℚ × ℚ) →ₚₗ[ℚ × ℚ] (ℚ × ℚ) :=
  e₁ • PolynomialLaw.id + e₂ • power (ℚ × ℚ) (ℚ × ℚ) 2

/-- The law `x ↦ e₁ x + e₂ x²` is multiplicative, as `e₁` and `e₂` are orthogonal idempotents. -/
theorem isMultiplicative_law : law.IsMultiplicative where
  toFun'_one S _ _ := by
    have h : e₁ + e₂ = 1 := by ext <;> simp
    rw [add_def_apply, smul_def_apply, smul_def_apply, id_apply', id_eq, power_toFun', one_pow,
      ← _root_.add_smul, h, _root_.one_smul]
  toFun'_mul x y := by
    simp only [add_def_apply, smul_def_apply, id_apply', id_eq, power_toFun', add_mul, mul_add,
      smul_mul_smul_comm, mul_pow]
    have h₁₁ : e₁ * e₁ = e₁ := by ext <;> simp
    have h₁₂ : e₁ * e₂ = 0 := by ext <;> simp
    have h₂₁ : e₂ * e₁ = 0 := by ext <;> simp
    have h₂₂ : e₂ * e₂ = e₂ := by ext <;> simp
    simp only [h₁₁, h₁₂, h₂₁, h₂₂, _root_.zero_smul, add_zero, zero_add, pow_two]

/-- The scalar coefficients of `x ↦ e₁ x + e₂ x²` are `e₁` in degree `1` and `e₂` in degree `2`. -/
theorem scalarCoeff_law : law.scalarCoeff = Finsupp.single 1 e₁ + Finsupp.single 2 e₂ := by
  simp [isHomogeneousOfDegree_id.scalarCoeff_eq, (isHomogeneousOfDegree_power 2).scalarCoeff_eq,
    ground_id_apply]

-- The law is homogeneous of no single degree ...
example (d : ℕ) : ¬ law.IsHomogeneousOfDegree d := by
  rw [isMultiplicative_law.isHomogeneousOfDegree_iff_scalarCoeff_eq_one, scalarCoeff_law]
  rcases eq_or_ne d 1 with rfl | h₁
  · simp [Prod.ext_iff]
  rcases eq_or_ne d 2 with rfl | h₂
  · simp [Prod.ext_iff]
  · simp [h₁.symm, h₂.symm]

-- ... but its component on `ℚ × 0` is the first projection, homogeneous of degree `1`, ...
example (x : ℚ × ℚ) : (law.scalarCoeffComponent 1).ground x = e₁ * x := by
  rw [ground_scalarCoeffComponent, scalarCoeff_law, ground_apply]
  simp only [add_def_apply, smul_def_apply, id_apply', id_eq, power_toFun']
  ext <;> simp

example : (law.scalarCoeffComponent 1).IsHomogeneousOfDegree 1 :=
  isMultiplicative_law.isHomogeneousOfDegree_scalarCoeffComponent 1

-- ... and its component on `0 × ℚ` is homogeneous of degree `2`.
example : (law.scalarCoeffComponent 2).IsHomogeneousOfDegree 2 :=
  isMultiplicative_law.isHomogeneousOfDegree_scalarCoeffComponent 2

end TauCeti.Examples.DegreeDecomposition
