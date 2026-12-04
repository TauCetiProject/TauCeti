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
the trigonometric form `cos((t - s) λ) + (sin((t - s) λ) / λ) A`. If `A² = 0`, the propagator is
`1 + (t - s) A` (`TauCeti.propagator_const_eq_one_add_of_sq_eq_zero`).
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
  refine propagator_eq_of_hasDerivAt (a := min s t) (b := max s t)
    (X := fun r : ℝ ↦ cosh ((r - s : ℝ) * κ) • 1 + (sinh ((r - s : ℝ) * κ) / κ) • A)
    continuousOn_const.integrableOn_Icc ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩ (fun r _ ↦ ?_) (by simp)
  -- `X' = κ sinh((r - s) κ) + cosh((r - s) κ) A = A X`, since `A² = κ²`.
  have hlin : HasDerivAt (fun y : ℂ ↦ (y - s) * κ) κ (r : ℂ) := by
    simpa using ((hasDerivAt_id (r : ℂ)).sub_const (s : ℂ)).mul_const κ
  have hc : HasDerivAt (fun r : ℝ ↦ cosh ((r - s : ℝ) * κ)) (sinh ((r - s : ℝ) * κ) * κ) r := by
    simpa using (hlin.ccosh).comp_ofReal
  have hs : HasDerivAt (fun r : ℝ ↦ sinh ((r - s : ℝ) * κ) / κ) (cosh ((r - s : ℝ) * κ)) r := by
    simpa [hκ] using (hlin.csinh.div_const κ).comp_ofReal
  refine ((hc.smul_const _).add (hs.smul_const _)).congr_deriv ?_
  simp only [← ContinuousLinearMap.mul_def, mul_add, mul_smul_comm, mul_one, hA, smul_smul]
  match_scalars <;> field_simp

/-- **Nilpotent constant coefficients.** If `A² = 0`, then `N(t, s) = 1 + (t - s) A` for the
constant coefficient `A`. -/
theorem propagator_const_eq_one_add_of_sq_eq_zero {A : E →L[ℂ] E} (hA : A * A = 0) (t s : ℝ) :
    propagator (fun _ ↦ A) t s = 1 + ((t - s : ℝ) : ℂ) • A := by
  refine propagator_eq_of_hasDerivAt (a := min s t) (b := max s t)
    (X := fun r : ℝ ↦ 1 + ((r - s : ℝ) : ℂ) • A)
    continuousOn_const.integrableOn_Icc ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩ (fun r _ ↦ ?_) (by simp)
  have hlin : HasDerivAt (fun r : ℝ ↦ ((r - s : ℝ) : ℂ)) 1 r := by
    simpa using (((hasDerivAt_id (r : ℂ)).sub_const (s : ℂ)).comp_ofReal)
  refine ((hlin.smul_const A).const_add 1).congr_deriv ?_
  simp only [← ContinuousLinearMap.mul_def, mul_add, mul_one, mul_smul_comm, hA, smul_zero,
    add_zero, one_smul]

end TauCeti
