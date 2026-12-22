/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Rescaling the parameter of a solution of the Cauchy–Riemann equation

For a real normed space `F` and an endomorphism `A` of `F` with `A² = -1`, a map `u : ℂ → F`
solves the Cauchy–Riemann equation `∂ₛu + A ∂ₜu = 0` at a point `z = s + i t` when
`Du(z) 1 + A (Du(z) i) = 0`. This holds exactly when `Du(z)` intertwines multiplication by `i` with
`A` (`LinearMap.forall_apply_I_mul_eq_iff`), so it survives every complex-linear change of the
parameter: `z ↦ u (c z)` solves it at `w` whenever `u` solves it at `c w`
(`TauCeti.cauchyRiemann_comp_mul_left`). For `|c| = 1` this is a rotation of the parameter, as for
a `J`-holomorphic disc read in a rotated normal frame.
-/

public section

open Complex

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Rescaling the parameter of a pseudoholomorphic map.** If `u : ℂ → F` solves the
Cauchy–Riemann equation `∂ₛu + A ∂ₜu = 0` at `c w`, for an endomorphism `A` with `A² = -1`, then
`z ↦ u (c z)` solves the same equation at `w`. -/
theorem cauchyRiemann_comp_mul_left {u : ℂ → F} {A : F →L[ℝ] F} {c w : ℂ}
    (hA : ∀ v, A (A v) = -v) (hCR : fderiv ℝ u (c * w) 1 + A (fderiv ℝ u (c * w) I) = 0) :
    fderiv ℝ (fun z ↦ u (c * z)) w 1 + A (fderiv ℝ (fun z ↦ u (c * z)) w I) = 0 := by
  -- The derivative of `u` at `c w` commutes with `i` and `A`.
  have hD := ((fderiv ℝ u (c * w) : ℂ →ₗ[ℝ] F).forall_apply_I_mul_eq_iff hA).2 hCR c
  simp only [ContinuousLinearMap.coe_coe] at hD
  -- The derivative of `z ↦ u (c z)` at `w` is `ζ ↦ Du(c w) (c ζ)`.
  have h := fderiv_comp_smul_apply (𝕜 := ℝ) u c w
  simp only [smul_eq_mul] at h
  rw [h, h, mul_one, mul_comm c I, hD, hA, add_neg_cancel]

end TauCeti
