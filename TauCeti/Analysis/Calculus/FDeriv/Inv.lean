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
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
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

The derivative of `z ↦ (g z)⁻¹` is bounded by `B / c²` when `c ≤ ‖g‖` and `‖dg‖ ≤ B`
(`TauCeti.norm_fderiv_inv_le`).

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
  -- Transport through the entry-function equivalence before using Pi differentiability.
  have hRows : DifferentiableAt 𝕜
      ((ofContinuousLinearEquiv 𝕜 : (ι → ι → 𝕜) ≃L[𝕜] Matrix ι ι 𝕜).symm) A :=
    (ofContinuousLinearEquiv 𝕜 : (ι → ι → 𝕜) ≃L[𝕜] Matrix ι ι 𝕜).symm.differentiableAt
  have hAdjRows : DifferentiableAt 𝕜 (fun B : Matrix ι ι 𝕜 ↦ of.symm B.adjugate) A := by
    simp only [coe_ofContinuousLinearEquiv_symm] at hRows
    exact differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
      differentiableAt_adjugate_apply id A
        (fun k l ↦ differentiableAt_pi.mp (differentiableAt_pi.mp hRows k) l) i j
  have hAdj : DifferentiableAt 𝕜 (adjugate : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) A := by
    simpa only [Function.comp_def, coe_ofContinuousLinearEquiv, Equiv.apply_symm_apply] using!
      (ofContinuousLinearEquiv 𝕜 : (ι → ι → 𝕜) ≃L[𝕜] Matrix ι ι 𝕜).differentiableAt.comp A
        hAdjRows
  have hInv : DifferentiableAt 𝕜 (fun B : Matrix ι ι 𝕜 ↦ B⁻¹) A := by
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Pi.inv_apply] using!
      (hd.inv hdet.ne_zero).fun_smul hAdj
  -- Differentiating B * B⁻¹ = 1 determines the differential on every direction.
  have hmul : (fun B : Matrix ι ι 𝕜 ↦ B * B⁻¹) =ᶠ[𝓝 A] fun _ ↦ 1 := by
    filter_upwards [hne] with B hB
    exact mul_nonsing_inv B hB.isUnit
  have hzero := ((hasFDerivAt_id A).fun_mul' hInv.hasFDerivAt).congr_of_eventuallyEq hmul.symm
  apply hInv.hasFDerivAt.congr_fderiv
  ext1 H
  have hz : H * A⁻¹ + A * fderiv 𝕜 Inv.inv A H = 0 := by
    have h := congrArg (fun L : Matrix ι ι 𝕜 →L[𝕜] Matrix ι ι 𝕜 ↦ L H)
      (hzero.unique (hasFDerivAt_const (1 : Matrix ι ι 𝕜) A))
    simpa [add_apply,
      smul_apply, smul_eq_mul, op_smul_eq_mul,
      ContinuousLinearMap.id_apply, add_comm] using! h
  have hz' := congrArg (fun M ↦ A⁻¹ * M) hz
  simpa [mul_add, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet,
    eq_neg_iff_add_eq_zero, add_comm, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply] using! hz'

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

/-- **The derivative of `1 / g`.** If `c ≤ ‖g z‖` with `c > 0` and `‖dg z‖ ≤ B`, then the
derivative of `z ↦ (g z)⁻¹` at `z` is at most `B / c²`. -/
theorem norm_fderiv_inv_le {g : F → 𝕜'} {z : F} {c B : ℝ} (hc : 0 < c) (hlow : c ≤ ‖g z‖)
    (hB : ‖fderiv 𝕜 g z‖ ≤ B) :
    ‖fderiv 𝕜 (fun z ↦ (g z)⁻¹) z‖ ≤ (c ^ 2)⁻¹ * B := by
  have hne : g z ≠ 0 := norm_pos_iff.1 (hc.trans_le hlow)
  by_cases hg : DifferentiableAt 𝕜 g z
  · have hd := (hasDerivAt_inv hne).comp_hasFDerivAt z hg.hasFDerivAt
    rw [show (fun z ↦ (g z)⁻¹) = Inv.inv ∘ g from rfl, hd.fderiv, norm_smul, norm_neg, norm_inv,
      norm_pow]
    gcongr
  -- Otherwise `g⁻¹` is not differentiable either, since `g = (g⁻¹)⁻¹`, and both derivatives vanish.
  · have hg' : ¬DifferentiableAt 𝕜 (fun z ↦ (g z)⁻¹) z := fun h ↦
      hg (by simpa only [Pi.inv_def, inv_inv] using h.inv (inv_ne_zero hne))
    rw [fderiv_zero_of_not_differentiableAt hg, norm_zero] at hB
    rw [fderiv_zero_of_not_differentiableAt hg', norm_zero]
    positivity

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
