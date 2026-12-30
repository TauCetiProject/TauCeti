/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Conformal
import TauCeti.LinearAlgebra.Complex.LinearPart

/-!
# The real derivative of a solution of the Cauchy–Riemann equation

A map `v` from `ℂ` to a complex normed space that is real differentiable at `z` and satisfies
`∂ₛv + i ∂ₜv = 0` there is complex differentiable at `z`, so its real derivative is
multiplication of `∂ₛv(z)` by complex scalars.

## Main results

* `DifferentiableAt.hasFDerivAt_smulRight_of_cauchyRiemann`: the real derivative of `v` at `z` is
  `ζ ↦ ζ ∂ₛv(z)`.
-/

public section

open Complex

/-- A map `v : ℂ → V` into a complex space that is real differentiable at `z` and solves the
Cauchy–Riemann equation `∂ₛv + i ∂ₜv = 0` there has derivative `ζ ↦ ζ ∂ₛv(z)`. -/
theorem DifferentiableAt.hasFDerivAt_smulRight_of_cauchyRiemann {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {v : ℂ → V} {z : ℂ} (hv : DifferentiableAt ℝ v z)
    (hCR : fderiv ℝ v z 1 + I • fderiv ℝ v z I = 0) :
    HasFDerivAt v ((ContinuousLinearMap.id ℝ ℂ).smulRight (fderiv ℝ v z 1)) z := by
  have hI : fderiv ℝ v z I = I • fderiv ℝ v z 1 :=
    (TauCeti.add_apply_eq_zero_iff_eq_apply (K := DistribSMul.toAddMonoidHom V I)
      (fun w ↦ by simp [smul_smul]) _ _).1 hCR
  exact ((complexOfReal_hasDerivAt hv hI).hasFDerivAt.restrictScalars ℝ).congr_fderiv
    (by ext; simp)
