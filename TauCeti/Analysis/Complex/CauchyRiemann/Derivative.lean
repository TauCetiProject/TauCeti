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
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.LinearAlgebra.Complex.LinearPart

/-!
# The real derivative of a solution of the Cauchy–Riemann equation

A map `v` from `ℂ` to a complex normed space that is real differentiable at `z` and satisfies
`∂ₛv + i ∂ₜv = 0` there is complex differentiable at `z`, so its real derivative is
multiplication of `∂ₛv(z)` by complex scalars. The same holds for a solution of
`∂ₛu + J(u) ∂ₜu = 0` at a point where the variable structure `J` is multiplication by `i`. For a
family of maps `w ↦ Φ (x, w)` depending on a parameter `x`, this gives the derivative of `Φ` in all
variables from the first jet of one slice and the derivative in the parameter.

## Main results

* `DifferentiableAt.hasFDerivAt_smulRight_of_cauchyRiemann`: the real derivative of `v` at `z` is
  `ζ ↦ ζ ∂ₛv(z)`.
* `TauCeti.fderiv_eq_restrictScalars_toSpanSingleton_of_add_apply_eq_zero`: the corresponding
  identity `fderiv ℝ u z ζ = ζ • fderiv ℝ u z 1` for a map `u` with `∂ₛu + J(u) ∂ₜu = 0`, read with
  `fderiv`, at a point where `J` is multiplication by `i`. No differentiability is assumed.
* `DifferentiableAt.hasFDerivAt_coprod_smulRight_of_cauchyRiemann`: the derivative of a map on
  `E × ℂ` one of whose slices `w ↦ Φ (x, w)` solves the equation.
-/

public section

open Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- A map `v : ℂ → F` into a complex space that is real differentiable at `z` and solves the
Cauchy–Riemann equation `∂ₛv + i ∂ₜv = 0` there has derivative `ζ ↦ ζ ∂ₛv(z)`. -/
theorem DifferentiableAt.hasFDerivAt_smulRight_of_cauchyRiemann {v : ℂ → F} {z : ℂ}
    (hv : DifferentiableAt ℝ v z)
    (hCR : fderiv ℝ v z 1 + I • fderiv ℝ v z I = 0) :
    HasFDerivAt v ((ContinuousLinearMap.id ℝ ℂ).smulRight (fderiv ℝ v z 1)) z := by
  have hI : fderiv ℝ v z I = I • fderiv ℝ v z 1 :=
    (TauCeti.add_apply_eq_zero_iff_eq_apply (K := DistribSMul.toAddMonoidHom F I)
      (fun w ↦ by simp [smul_smul]) _ _).1 hCR
  exact ((complexOfReal_hasDerivAt hv hI).hasFDerivAt.restrictScalars ℝ).congr_fderiv
    (by ext; simp)

/-- **The first jet of a pseudoholomorphic disc at a point where the structure is standard.** If
`fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0` and `J (u z)` is multiplication by `i`, then the map
`fderiv ℝ u z` is complex linear: `fderiv ℝ u z w = w • fderiv ℝ u z 1`. When `u` is real
differentiable at `z`, this says that the derivative of the solution `u` of `∂ₛu + J(u) ∂ₜu = 0` is
`w ↦ w • ∂ₛu(z)`; otherwise both sides are `0`, the value of `fderiv` there. -/
theorem TauCeti.fderiv_eq_restrictScalars_toSpanSingleton_of_add_apply_eq_zero {u : ℂ → F}
    {J : F → F →L[ℝ] F} {z : ℂ} (hJ : ∀ v, J (u z) v = I • v)
    (hu : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) :
    fderiv ℝ u z =
      (ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℝ u z 1)).restrictScalars ℝ := by
  rw [hJ] at hu
  by_cases h : DifferentiableAt ℝ u z
  · exact (h.hasFDerivAt_smulRight_of_cauchyRiemann hu).fderiv.trans (by ext; simp)
  · simp [fderiv_zero_of_not_differentiableAt h]

/-- **The derivative of a family of maps with a slice solving the Cauchy–Riemann equation.** Let
`Φ : E × ℂ → F` be differentiable at `(p, z)`, let `x ↦ Φ (x, z)` have derivative `ι` at `p`, and
let the slice `w ↦ Φ (p, w)` solve the Cauchy–Riemann equation at `z`, with derivative `ξ` in the
direction `1`. Then `Φ` has derivative `(v, ζ) ↦ ι v + ζ ξ` at `(p, z)`. -/
theorem DifferentiableAt.hasFDerivAt_coprod_smulRight_of_cauchyRiemann {Φ : E × ℂ → F}
    {ι : E →L[ℝ] F} {ξ : F} {p : E} {z : ℂ} (hΦ : DifferentiableAt ℝ Φ (p, z))
    (hι : HasFDerivAt (fun x ↦ Φ (x, z)) ι p) (hξ : fderiv ℝ (fun w ↦ Φ (p, w)) z 1 = ξ)
    (hCR : fderiv ℝ (fun w ↦ Φ (p, w)) z 1 + I • fderiv ℝ (fun w ↦ Φ (p, w)) z I = 0) :
    HasFDerivAt Φ (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ)) (p, z) := by
  have hslice : DifferentiableAt ℝ (fun w ↦ Φ (p, w)) z := hΦ.comp z (by fun_prop)
  have hD := (hslice.hasFDerivAt_smulRight_of_cauchyRiemann hCR).fderiv
  convert hΦ.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun q ↦ ?_
  rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hΦ, hι.fderiv, hD, hξ]
  simp
