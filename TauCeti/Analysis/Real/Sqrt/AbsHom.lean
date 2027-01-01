/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# The characters `|·|` and `√|·|` of the real numbers

The square root of the absolute value is a multiplicative map `ℝ →*₀ ℝ`, `TauCeti.sqrtAbsHom`. Both
it and Mathlib's `absHom` are continuous, which is recorded here as instances of
`Fact (ContinuousOn χ {0}ᶜ)`: continuity away from zero is the natural hypothesis on a
multiplicative map `χ : ℝ →*₀ ℝ`, since it also holds for characters such as `|·|⁻¹` and the sign.
-/

public section

namespace TauCeti

/-- The character `|·|` is continuous away from zero. -/
instance : Fact (ContinuousOn (absHom : ℝ →*₀ ℝ) {0}ᶜ) := ⟨continuous_abs.continuousOn⟩

/-- The multiplicative character `x ↦ √|x|` of the real numbers. -/
noncomputable def sqrtAbsHom : ℝ →*₀ ℝ where
  toFun x := √|x|
  map_zero' := by rw [abs_zero, Real.sqrt_zero]
  map_one' := by rw [abs_one, Real.sqrt_one]
  map_mul' x y := by rw [abs_mul, Real.sqrt_mul (abs_nonneg x)]

@[simp]
theorem sqrtAbsHom_apply (x : ℝ) : sqrtAbsHom x = √|x| := (rfl)

/-- The character `√|·|` is continuous away from zero. -/
instance : Fact (ContinuousOn sqrtAbsHom {0}ᶜ) :=
  ⟨(continuous_abs.sqrt.congr fun x ↦ (sqrtAbsHom_apply x).symm).continuousOn⟩

end TauCeti
