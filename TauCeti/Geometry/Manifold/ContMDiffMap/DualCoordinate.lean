/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension.DualCovector
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Linear coordinate functions on a space identified with a dual space

Let `V` be a finite-dimensional normed space over a complete field `𝕜`, and let `e : V ≃ W*` be a
linear equivalence with the dual of a vector space `W`. Every element `ξ` of `W` defines the linear
function `ℓ_ξ(v) = e v ξ` on `V`. This file defines it as a smooth function on the manifold `V`,
`LinearEquiv.coordinate e ξ`, and computes its differential, which is the covector of `ξ` under
`LinearEquiv.covectorEquiv`.

## Main definitions

* `LinearEquiv.coordinate`: the linear function `ℓ_ξ` on `V ≃ W*` of an element `ξ` of `W`, as a
  linear map from `W` to the smooth functions on `V`.

## Main results

* `LinearEquiv.ofContDiff_eq_coordinate`: every linear function on `V` is a function `ℓ_ξ`.
* `LinearEquiv.fderiv_coordinate`, `LinearEquiv.mvfderiv_coordinate`: the differential of `ℓ_ξ` is
  the covector of `ξ`.
* `LinearEquiv.covectorEquiv_comp_fromTangentSpace`: a covector at a point of the manifold `V` and
  the same covector of `V` have the same element of `W`.
-/

public section

noncomputable section

open Manifold Module
open scoped ContDiff

namespace LinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  {W : Type*} [AddCommGroup W] [Module 𝕜 W] (e : V ≃ₗ[𝕜] Dual 𝕜 W)

/-- Identifying the tangent space of `V` at `v` with `V` does not change the element of `W` of a
covector. -/
@[simp]
theorem covectorEquiv_comp_fromTangentSpace (v : V) (α : V →L[𝕜] 𝕜) :
    e.covectorEquiv (α ∘L (NormedSpace.fromTangentSpace (𝕜 := 𝕜) v :
      TangentSpace 𝓘(𝕜, V) v →L[𝕜] V) :) = e.covectorEquiv α :=
  congrArg e.covectorEquiv <| ContinuousLinearMap.ext fun w ↦
    congrArg α (NormedSpace.fromTangentSpace_apply (𝕜 := 𝕜) v w)

/-- The linear function `ℓ_ξ(v) = e v ξ` on `V ≃ W*` of an element `ξ` of `W`. -/
def coordinate : W →ₗ[𝕜] C^∞⟮𝓘(𝕜, V), V; 𝕜⟯ where
  toFun ξ := .ofContDiff (e.covectorEquiv.symm ξ) (e.covectorEquiv.symm ξ).contDiff
  map_add' ξ η := by ext v; simp
  map_smul' c ξ := by ext v; simp

/-- The function `ℓ_ξ` is the covector of `ξ`. -/
theorem coe_coordinate (ξ : W) : ⇑(e.coordinate ξ) = e.covectorEquiv.symm ξ :=
  ContMDiffMap.coe_ofContDiff _ _

/-- The function `ℓ_ξ` takes the value `e v ξ` at `v`. -/
@[simp]
theorem coordinate_apply (ξ : W) (v : V) : e.coordinate ξ v = e v ξ := by
  rw [coe_coordinate, covectorEquiv_symm_apply]

/-- Every linear function on `V ≃ W*` is the function `ℓ_ξ` of an element `ξ` of `W`. -/
theorem ofContDiff_eq_coordinate (α : V →L[𝕜] 𝕜) :
    .ofContDiff α α.contDiff = e.coordinate (e.covectorEquiv α) := by
  ext v
  simp

/-- The derivative of the linear function `ℓ_ξ` is the covector of `ξ`: its functional derivative
is `ξ`. -/
@[simp]
theorem fderiv_coordinate (ξ : W) (v : V) :
    fderiv 𝕜 (e.coordinate ξ) v = e.covectorEquiv.symm ξ := by
  rw [coe_coordinate, ContinuousLinearMap.fderiv]

/-- The differential of the linear function `ℓ_ξ`, on the manifold `V`, is the covector of `ξ`. -/
theorem mvfderiv_coordinate (ξ : W) (v : V) :
    mvfderiv 𝓘(𝕜, V) (e.coordinate ξ) v = e.covectorEquiv.symm ξ :=
  ContinuousLinearMap.ext fun w ↦
    (TauCeti.mvfderiv_eq_fderiv_apply _ v w).trans (DFunLike.congr_fun (fderiv_coordinate e ξ v) w)

end LinearEquiv
