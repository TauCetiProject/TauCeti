/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Trace.Complex

/-!
# Symmetric real-linear maps of `ℂ` and trace-free generators

A real-linear map `S` of `ℂ` is symmetric for the real inner product exactly when its matrix in the
basis `(1, I)` is symmetric, that is when `(S I).re = (S 1).im`. The real trace of `i S` is
`(S I).re - (S 1).im` (`LinearMap.trace_complex_apply`), so `S` is symmetric exactly when `i S` is
trace-free (`ContinuousLinearMap.isSymmetric_iff_trace_I_smul_comp_eq_zero`). This identifies the
symmetric loops `S` with the trace-free generators `i S` of the linear equations `w' = i S w`.

## Main results

* `ContinuousLinearMap.isSymmetric_iff_trace_I_smul_comp_eq_zero`: `S` is symmetric exactly when
  `i S` is trace-free.
-/

public section

open Complex
open scoped RealInnerProductSpace

namespace ContinuousLinearMap

/-- **A real-linear map of `ℂ` is symmetric exactly when `i S` is trace-free.** A real-linear map
`S` of `ℂ` is symmetric for the real inner product exactly when `i S`, the generator of the linear
equation `w' = i S w`, has trace zero. -/
theorem isSymmetric_iff_trace_I_smul_comp_eq_zero (S : ℂ →L[ℝ] ℂ) :
    (S : ℂ →ₗ[ℝ] ℂ).IsSymmetric ↔
      LinearMap.trace ℝ ℂ ((I • ContinuousLinearMap.id ℝ ℂ) ∘L S : ℂ →L[ℝ] ℂ) = 0 := by
  have htr : LinearMap.trace ℝ ℂ ((I • ContinuousLinearMap.id ℝ ℂ) ∘L S : ℂ →L[ℝ] ℂ) =
      (S I).re - (S 1).im := by
    rw [LinearMap.trace_complex_apply]
    simp
    ring
  have hS (z : ℂ) : S z = z.re • S 1 + z.im • S I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  rw [htr, sub_eq_zero]
  constructor
  · intro h
    simpa [Complex.inner] using (h 1 I).symm
  · intro h v w
    simp only [ContinuousLinearMap.coe_coe]
    rw [hS v, hS w]
    simp only [Complex.inner, Complex.real_smul, mul_re, mul_im, add_re, add_im, ofReal_re,
      ofReal_im, conj_re, conj_im]
    linear_combination (v.im * w.re - v.re * w.im) * h

end ContinuousLinearMap
