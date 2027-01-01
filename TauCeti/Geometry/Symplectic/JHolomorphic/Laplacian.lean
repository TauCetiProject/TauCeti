/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Laplacian of a `J`-holomorphic map

Let `V` be a real normed space carrying a family `J : V → (V →L[ℝ] V)` of linear maps with
`J(x)² = -1`, an almost complex structure written in local coordinates. A map `u : ℂ → V`, with
`s + i t` the coordinate on `ℂ`, is `J`-holomorphic when it solves the Cauchy--Riemann equation
`∂ₜu = J(u) ∂ₛu`. Differentiating this equation expresses the Laplacian of `u` through its first
derivatives:

`Δu = DJ(J ∂ₛu) ∂ₛu + J DJ(∂ₛu) ∂ₛu`,

with `J` and its derivative `DJ` taken at `u`. In particular `u` is harmonic when `J` is constant.

## Main results

* `TauCeti.JHolomorphic.laplacian_eq_of_cauchyRiemann`: the formula for `Δu`.
-/

public section

namespace TauCeti.JHolomorphic

open Complex Filter InnerProductSpace Laplacian Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Laplacian of a `J`-holomorphic map.** If `u : ℂ → V` is `C²` at `z` and solves the
Cauchy--Riemann equation `∂ₜu = J(u) ∂ₛu` near `z`, where `J` is differentiable at `u z` and
`J(u z)² = -1`, then `Δu = DJ(J ∂ₛu) ∂ₛu + J DJ(∂ₛu) ∂ₛu` at `z`. -/
theorem laplacian_eq_of_cauchyRiemann {J : V → V →L[ℝ] V} {u : ℂ → V} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hJ : DifferentiableAt ℝ J (u z))
    (hsq : ∀ v, J (u z) (J (u z) v) = -v)
    (hCR : ∀ᶠ y in 𝓝 z, fderiv ℝ u y I = J (u y) (fderiv ℝ u y 1)) :
    Δ u z = fderiv ℝ J (u z) (J (u z) (fderiv ℝ u z 1)) (fderiv ℝ u z 1) +
      J (u z) (fderiv ℝ J (u z) (fderiv ℝ u z 1) (fderiv ℝ u z 1)) := by
  have h1 := ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h0 := (hu.differentiableAt two_ne_zero).hasFDerivAt
  have hl := h1.clm_apply (hasFDerivAt_const I z)
  have hr := (hJ.hasFDerivAt.comp z h0).clm_apply (h1.clm_apply (hasFDerivAt_const (1 : ℂ) z))
  have e := (hl.congr_of_eventuallyEq
    (show (fun y ↦ J (u y) (fderiv ℝ u y 1)) =ᶠ[𝓝 z] _ from hCR.mono fun _ h ↦ h.symm)).unique hr
  have eI := DFunLike.congr_fun e I
  have e1 := DFunLike.congr_fun e 1
  have hsymm := (hu.isSymmSndFDerivAt (by simp)).eq 1 I
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply] at eI e1
  rw [hsymm] at e1
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [eI, e1, hCR.self_of_nhds]
  simp only [map_add, hsq]
  abel

end TauCeti.JHolomorphic
