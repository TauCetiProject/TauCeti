/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special

/-!
# Smoothness of the action of the special orthogonal group on the sphere

The special unitary group `specialUnitaryGroup ι ℝ`, that is the special orthogonal group, acts on
the unit sphere of `EuclideanSpace ℝ ι` by matrix-vector multiplication
(`Matrix.instMulActionSpecialUnitaryGroupUnitSphere`). For each point `x` of the sphere, the orbit
map `g ↦ g • x` is smooth for the Lie group structure of the group and the manifold structure of
the sphere (`Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`): read in the ambient space, it
is the linear map `A ↦ A x` composed with the inclusion of the group into the matrices.

## Main results

* `Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`: the orbit map `g ↦ g • x` of a point of
  the unit sphere is smooth.
-/

public section

open Metric Module
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orbit map `g ↦ g • x` of a point `x` of the unit sphere of `EuclideanSpace ℝ ι` under the
special orthogonal group is smooth: read in `EuclideanSpace ℝ ι`, it is the linear map `A ↦ A x`
composed with the inclusion of the group into the matrices. -/
theorem contMDiff_smul_unitSphere {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = m + 1)]
    (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    ContMDiff (model ι ℝ) (𝓡 m) ∞ fun g : specialUnitaryGroup ι ℝ ↦ g • x := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun A := WithLp.toLp 2 (A *ᵥ WithLp.ofLp (x : EuclideanSpace ℝ ι))
      map_add' A B := by rw [add_mulVec, WithLp.toLp_add]
      map_smul' c A := by rw [smul_mulVec, WithLp.toLp_smul, RingHom.id_apply] }
  have h : ContMDiff (model ι ℝ) 𝓘(ℝ, EuclideanSpace ℝ ι) ∞
      fun g : specialUnitaryGroup ι ℝ ↦ L g :=
    L.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_val
  have hL (g : specialUnitaryGroup ι ℝ) : L g = ((g • x : sphere _ 1) : EuclideanSpace ℝ ι) :=
    (coe_specialUnitaryGroup_smul_unitSphere g x).symm
  convert h.codRestrict_sphere fun g ↦ hL g ▸ (g • x).property using 1
  ext g : 2
  exact (hL g).symm

end Matrix.specialUnitaryGroup
