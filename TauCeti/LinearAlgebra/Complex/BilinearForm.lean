/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.DetRatio
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Real bilinear forms on the complex plane

The diagonal of a symmetric form is a quadratic polynomial in the real and imaginary coordinates
(`LinearMap.BilinForm.IsSymm.apply_self_eq_re_im`). Its determinant in the basis `1, I` is
positive when the form is positive definite (`LinearMap.BilinForm.IsSymm.gram_det_pos`).
-/

public section

namespace LinearMap.BilinForm

open Complex

/-- The diagonal of a symmetric real bilinear form on `ℂ`, in the basis `1, I`. -/
theorem IsSymm.apply_self_eq_re_im {B : LinearMap.BilinForm ℝ ℂ}
    (hs : B.IsSymm) (z : ℂ) :
    B z z = B 1 1 * z.re ^ 2 + 2 * B 1 I * z.re * z.im + B I I * z.im ^ 2 := by
  rw [B.apply_eq_re_smul_one_add_im_smul_I z]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, (B 1).apply_eq_re_smul_one_add_im_smul_I z,
    (B I).apply_eq_re_smul_one_add_im_smul_I z, smul_eq_mul, hs.eq I 1]
  ring

/-- The Gram determinant of a symmetric positive-definite real form on `ℂ` in the basis
`(1, I)` is positive. -/
theorem IsSymm.gram_det_pos {B : LinearMap.BilinForm ℝ ℂ} (hs : B.IsSymm)
    (hp : B.toQuadraticMap.PosDef) :
    0 < B 1 1 * B I I - B 1 I ^ 2 := by
  have hdet := basisOneI.det_bilinFormToMatrix_pos hs.eq hp
  rw [Matrix.det_fin_two] at hdet
  simp only [toMatrix_apply, coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hdet
  rwa [hs.eq I 1, ← pow_two] at hdet

end LinearMap.BilinForm
