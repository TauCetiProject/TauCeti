/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Dual.InnerSL

/-!
# The gradients of a complex linear functional

Let `E` be a complex Hilbert space with a real inner product of the same norm, which is then the
real part of the Hermitian one. The real and imaginary parts of a complex linear functional `φ` are
real linear functionals, represented for the real inner product by the vectors
`ContinuousLinearMap.reGradient` and `ContinuousLinearMap.imGradient`. In terms of the vector `φ♯`
which represents `φ` for the Hermitian inner product, these are `φ♯` and `i φ♯`.

## Main results

* `ContinuousLinearMap.reGradient_restrictScalars`: the gradient of the real part of `φ` is `φ♯`.
* `ContinuousLinearMap.imGradient_restrictScalars`: the gradient of the imaginary part of `φ` is
  `i φ♯`.
* `InnerProductSpace.inverse_innerSL_reCLM_comp_restrictScalars`: the first result for the inverse
  of the real Riesz map `innerSL ℝ`.
-/

public section

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]

namespace ContinuousLinearMap

/-- For a Hermitian inner product and a real inner product with the same norm, the gradient of the
real part of a complex linear functional `φ` is the vector which represents `φ`. -/
@[simp]
theorem reGradient_restrictScalars (φ : E →L[ℂ] ℂ) :
    (φ.restrictScalars ℝ).reGradient = (toDual ℂ E).symm φ := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_reGradient, TauCeti.inner_real_eq_re_inner ℂ, toDual_symm_apply,
    coe_restrictScalars', RCLike.re_eq_complex_re]

/-- For a Hermitian inner product and a real inner product with the same norm, the gradient of the
imaginary part of a complex linear functional `φ` is `i` times the vector which represents `φ`. -/
@[simp]
theorem imGradient_restrictScalars (φ : E →L[ℂ] ℂ) :
    (φ.restrictScalars ℝ).imGradient = Complex.I • (toDual ℂ E).symm φ := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_imGradient, TauCeti.inner_real_eq_re_inner ℂ, inner_smul_left, toDual_symm_apply,
    coe_restrictScalars', RCLike.re_eq_complex_re]
  simp

end ContinuousLinearMap

/-- For a Hermitian inner product and a real inner product with the same norm, the inverse of the
real Riesz map sends the real part of a complex linear functional `φ` to the vector which represents
`φ`. -/
theorem InnerProductSpace.inverse_innerSL_reCLM_comp_restrictScalars (φ : E →L[ℂ] ℂ) :
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).inverse (Complex.reCLM.comp (φ.restrictScalars ℝ)) =
      (toDual ℂ E).symm φ := by
  rw [inverse_innerSL_apply, ← φ.reGradient_restrictScalars]
  refine toDual_symm_eq_of_forall_apply_eq_inner fun w ↦ ?_
  rw [ContinuousLinearMap.inner_reGradient, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
