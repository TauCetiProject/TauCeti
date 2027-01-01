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
* `ContinuousLinearMap.inner_real_toDual_symm`, `ContinuousLinearMap.inner_real_I_smul_toDual_symm`:
  the real inner products of `φ♯` and `i φ♯` with a vector `v` are the real and the imaginary part
  of `φ v`.
* `ContinuousLinearMap.inverse_innerSL_reCLM_comp_restrictScalars`: the first result for the inverse
  of the real Riesz map `innerSL ℝ`.
-/

public section

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]

namespace ContinuousLinearMap

omit [IsScalarTower ℝ ℂ E] in
/-- For a Hermitian inner product and a real inner product with the same norm, the real inner
product with the vector which represents a complex linear functional `φ` is the real part of `φ`. -/
@[simp]
theorem inner_real_toDual_symm (φ : E →L[ℂ] ℂ) (v : E) :
    inner ℝ ((toDual ℂ E).symm φ) v = (φ v).re := by
  rw [TauCeti.inner_real_eq_re_inner ℂ, toDual_symm_apply, RCLike.re_eq_complex_re]

omit [IsScalarTower ℝ ℂ E] in
/-- For a Hermitian inner product and a real inner product with the same norm, the real inner
product with `i` times the vector which represents a complex linear functional `φ` is the imaginary
part of `φ`. -/
@[simp]
theorem inner_real_I_smul_toDual_symm (φ : E →L[ℂ] ℂ) (v : E) :
    inner ℝ (Complex.I • (toDual ℂ E).symm φ) v = (φ v).im := by
  rw [TauCeti.inner_real_eq_re_inner ℂ, inner_smul_left, toDual_symm_apply,
    RCLike.re_eq_complex_re]
  simp

/-- For a Hermitian inner product and a real inner product with the same norm, the gradient of the
real part of a complex linear functional `φ` is the vector which represents `φ`. -/
@[simp]
theorem reGradient_restrictScalars (φ : E →L[ℂ] ℂ) :
    (φ.restrictScalars ℝ).reGradient = (toDual ℂ E).symm φ := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_reGradient, inner_real_toDual_symm, coe_restrictScalars']

/-- For a Hermitian inner product and a real inner product with the same norm, the gradient of the
imaginary part of a complex linear functional `φ` is `i` times the vector which represents `φ`. -/
@[simp]
theorem imGradient_restrictScalars (φ : E →L[ℂ] ℂ) :
    (φ.restrictScalars ℝ).imGradient = Complex.I • (toDual ℂ E).symm φ := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_imGradient, inner_real_I_smul_toDual_symm, coe_restrictScalars']

/-- For a Hermitian inner product and a real inner product with the same norm, the inverse of the
real Riesz map sends the real part of a complex linear functional `φ` to the vector which represents
`φ`. -/
theorem inverse_innerSL_reCLM_comp_restrictScalars (φ : E →L[ℂ] ℂ) :
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).inverse (Complex.reCLM.comp (φ.restrictScalars ℝ)) =
      (toDual ℂ E).symm φ := by
  rw [StrongDual.inverse_innerSL_apply, ← φ.reGradient_restrictScalars]
  refine toDual_symm_eq_of_forall_apply_eq_inner fun w ↦ ?_
  rw [inner_reGradient, comp_apply, Complex.reCLM_apply]

end ContinuousLinearMap
