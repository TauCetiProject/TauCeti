/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Propagator
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Constant coefficients squaring to a complex scalar

For a constant coefficient `A` on a complex Banach space with `A² = κ²` for a nonzero complex
number `κ`, the propagator is `N(t, s) = cosh((t - s) κ) + (sinh((t - s) κ) / κ) A`
(`TauCeti.propagator_const_eq_cosh_add_sinh_of_sq_eq`). This is the complex form of
`TauCeti.propagator_const_eq_cosh_add_sinh`, which takes `κ` real; for imaginary `κ = iλ` it is
the trigonometric form `cos((t - s) λ) + (sin((t - s) λ) / λ) A`. Both are instances of
`TauCeti.propagator_const_eq_smul_one_add_smul`.
-/

public section

open Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- **Constant coefficients squaring to a complex scalar.** If `A² = κ²` with `κ ≠ 0` complex,
then `N(t, s) = cosh((t - s) κ) + (sinh((t - s) κ) / κ) A` for the constant coefficient `A`. -/
theorem propagator_const_eq_cosh_add_sinh_of_sq_eq {A : E →L[ℂ] E} {κ : ℂ} (hκ : κ ≠ 0)
    (hA : A * A = κ ^ 2 • 1) (t s : ℝ) :
    propagator (fun _ ↦ A) t s =
      cosh ((t - s : ℝ) * κ) • 1 + (sinh ((t - s : ℝ) * κ) / κ) • A := by
  have hlin (u : ℝ) : HasDerivAt (fun y : ℂ ↦ y * κ) κ (u : ℂ) := by
    simpa using (hasDerivAt_id (u : ℂ)).mul_const κ
  refine propagator_const_eq_smul_one_add_smul hA (f := fun u : ℝ ↦ cosh (u * κ))
    (g := fun u : ℝ ↦ sinh (u * κ) / κ) (fun u ↦ ?_) (fun u ↦ ?_) (by simp) (by simp) t s
  · -- `cosh' = κ sinh = κ² (sinh / κ)`
    convert ((hlin u).ccosh).comp_ofReal using 1
    field_simp
  · simpa [hκ] using ((hlin u).csinh.div_const κ).comp_ofReal

end TauCeti
