/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Derivatives of inversion and maps precomposed with inversion

Precomposition with inversion of a map out of a normed field is treated in
`TauCeti.Analysis.Calculus.FDeriv.Comp` (`TauCeti.fderiv_comp_inv_apply`,
`TauCeti.norm_fderiv_comp_inv`), which this file imports.

For an invertible finite matrix, inversion has differential `H ↦ -(A⁻¹ * H * A⁻¹)`.
Matrices carry the operator norm, and the scalar field need not be complete.

Over `ℂ` as a real plane, multiplication by `-(w ^ 2)⁻¹` commutes with `I`, so inversion preserves
the Cauchy--Riemann equation `∂ₜu = A ∂ₛu` for an operator `A` with `A² = -1`
(`TauCeti.fderiv_comp_inv_apply_I_eq`).

The map `w ↦ -w⁻¹` has derivative `(w ^ 2)⁻¹` at `w ≠ 0` (`TauCeti.hasDerivAt_neg_inv`). Unlike
the inversion, over `ℂ` it maps the closed upper half-plane to itself, so it is the coordinate in
which the end at infinity of a half-plane is read off near zero, with derivatives taken within sets
(`TauCeti.fderivWithin_comp_neg_inv_apply`, `TauCeti.fderivWithin_comp_neg_inv_apply_I_eq`).
-/

public section

open Filter
open scoped Topology Matrix.Norms.Operator RightActions

namespace Matrix

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- At an invertible matrix, inversion has differential `H ↦ -(A⁻¹ * H * A⁻¹)`.
No scalar completeness assumption is needed. -/
theorem hasFDerivAt_inv {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι 𝕜} (hdet : IsUnit A.det) :
    HasFDerivAt (Inv.inv : Matrix ι ι 𝕜 → Matrix ι ι 𝕜)
      (-ContinuousLinearMap.mulLeftRight 𝕜 (Matrix ι ι 𝕜) A⁻¹ A⁻¹) A := by
  have hd := differentiable_det A
  have hne := hd.continuousAt.eventually_ne hdet.ne_zero
  have hu : ∀ᶠ B in 𝓝 A, IsUnit B :=
    hne.mono fun B hB ↦ B.isUnit_iff_isUnit_det.mpr hB.isUnit
  have h := (hasFDerivAt_id (𝕜 := 𝕜) A).ringInverse_of_eventually_isUnit hu
  rw [show (Inv.inv : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) = Ring.inverse from
    funext nonsing_inv_eq_ringInverse]
  simpa only [id_eq, ContinuousLinearMap.comp_id] using h

end Matrix

namespace TauCeti

variable {𝕜 𝕜' F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Inversion preserves the Cauchy--Riemann equation.** If `u` solves `∂ₜu = A ∂ₛu` at `w⁻¹`,
where `A` squares to `-1`, then the inverted map `w ↦ u w⁻¹` solves it at `w ≠ 0`: the
differential of the inversion is multiplication by `-w⁻²`, which commutes with `I`. -/
theorem fderiv_comp_inv_apply_I_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℂ → E} {A : E →L[ℝ] E} {w : ℂ} (hw : w ≠ 0)
    (hCR : fderiv ℝ u w⁻¹ Complex.I = A (fderiv ℝ u w⁻¹ 1)) (hA : ∀ v, A (A v) = -v) :
    fderiv ℝ (fun w ↦ u w⁻¹) w Complex.I = A (fderiv ℝ (fun w ↦ u w⁻¹) w 1) := by
  rw [fderiv_comp_inv_apply hw, fderiv_comp_inv_apply hw, mul_one]
  exact (fderiv ℝ u w⁻¹ : ℂ →ₗ[ℝ] E).apply_mul_I_eq_of_apply_I_eq (A := A) hCR hA _

/-- The map `w ↦ -w⁻¹` has derivative `(w ^ 2)⁻¹` at `w ≠ 0`. -/
theorem hasDerivAt_neg_inv {w : 𝕜'} (hw : w ≠ 0) : HasDerivAt (fun w : 𝕜' ↦ -w⁻¹) (w ^ 2)⁻¹ w :=
  (hasDerivAt_inv hw).fun_neg.congr_deriv (neg_neg _)

/-- The derivative within `s` of `w ↦ u (-w⁻¹)` at `w ≠ 0` is the derivative of `u` within `t` at
`-w⁻¹` precomposed with multiplication by `(w ^ 2)⁻¹`, the derivative of `w ↦ -w⁻¹`, when this map
sends `s` into `t`, `u` is differentiable within `t` at `-w⁻¹`, and `s` has unique derivatives
at `w`. -/
theorem fderivWithin_comp_neg_inv_apply {u : 𝕜' → F} {s t : Set 𝕜'} {w : 𝕜'} (hw : w ≠ 0)
    (hu : DifferentiableWithinAt 𝕜 u t (-w⁻¹)) (hst : Set.MapsTo (fun w ↦ -w⁻¹) s t)
    (hs : UniqueDiffWithinAt 𝕜 s w) (h : 𝕜') :
    fderivWithin 𝕜 (fun w ↦ u (-w⁻¹)) s w h = fderivWithin 𝕜 u t (-w⁻¹) ((w ^ 2)⁻¹ * h) := by
  have hφ : HasFDerivAt (fun w : 𝕜' ↦ -w⁻¹)
      ((ContinuousLinearMap.smulRight (1 : 𝕜' →L[𝕜'] 𝕜') (w ^ 2)⁻¹).restrictScalars 𝕜) w :=
    (hasDerivAt_neg_inv hw).hasFDerivAt.restrictScalars 𝕜
  have hv : HasFDerivWithinAt (fun w ↦ u (-w⁻¹)) ((fderivWithin 𝕜 u t (-w⁻¹)).comp
      ((ContinuousLinearMap.smulRight (1 : 𝕜' →L[𝕜'] 𝕜') (w ^ 2)⁻¹).restrictScalars 𝕜)) s w :=
    hu.hasFDerivWithinAt.comp w hφ.hasFDerivWithinAt hst
  rw [hv.fderivWithin hs]
  simp [mul_comm]

/-- **The map `w ↦ -w⁻¹` preserves the Cauchy--Riemann equation.** If `u` solves
`∂ₜu = A ∂ₛu` at `-w⁻¹`, with derivatives within `t` and `A` squaring to `-1`, then
`w ↦ u (-w⁻¹)` solves it at `w ≠ 0`, with derivatives within `s`, under the hypotheses of
`TauCeti.fderivWithin_comp_neg_inv_apply`: the derivative of `w ↦ -w⁻¹` is multiplication by
`(w ^ 2)⁻¹`, which commutes with `I`. -/
theorem fderivWithin_comp_neg_inv_apply_I_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℂ → E} {A : E →L[ℝ] E} {s t : Set ℂ} {w : ℂ} (hw : w ≠ 0)
    (hu : DifferentiableWithinAt ℝ u t (-w⁻¹)) (hst : Set.MapsTo (fun w ↦ -w⁻¹) s t)
    (hs : UniqueDiffWithinAt ℝ s w)
    (hCR : fderivWithin ℝ u t (-w⁻¹) Complex.I = A (fderivWithin ℝ u t (-w⁻¹) 1))
    (hA : ∀ v, A (A v) = -v) :
    fderivWithin ℝ (fun w ↦ u (-w⁻¹)) s w Complex.I =
      A (fderivWithin ℝ (fun w ↦ u (-w⁻¹)) s w 1) := by
  rw [fderivWithin_comp_neg_inv_apply hw hu hst hs, fderivWithin_comp_neg_inv_apply hw hu hst hs,
    mul_one]
  exact (fderivWithin ℝ u t (-w⁻¹) : ℂ →ₗ[ℝ] E).apply_mul_I_eq_of_apply_I_eq (A := A) hCR hA _

end TauCeti
