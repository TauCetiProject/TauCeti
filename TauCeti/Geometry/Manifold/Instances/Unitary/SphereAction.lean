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
# Smoothness of the action of the special unitary group on the sphere

The special unitary group `specialUnitaryGroup ι 𝕜` acts on the unit sphere of `EuclideanSpace 𝕜 ι`
by matrix-vector multiplication (`Matrix.instMulActionSpecialUnitaryGroupUnitSphere`); for `𝕜 = ℝ`
this is the action of the special orthogonal group. For each point `x` of the sphere, the orbit
map `g ↦ g • x` is smooth for the Lie group structure of the group and the manifold structure of
the sphere (`Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`): read in the ambient space, it
is the linear map `A ↦ A x` (`Matrix.applyEuclideanCLM`) composed with the inclusion of the group
into the matrices.

## Main definitions

* `Matrix.applyEuclideanCLM`: evaluation `A ↦ A v` of matrices at a fixed vector, as a continuous
  linear map to Euclidean space.

## Main results

* `Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`: the orbit map `g ↦ g • x` of a point of
  the unit sphere is smooth.
-/

public section

open Metric Module
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace Matrix

section applyEuclideanCLM

variable {κ ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- Evaluation `A ↦ A v` of matrices at a fixed vector `v`, as a continuous linear map to
`EuclideanSpace 𝕜 κ`. -/
def applyEuclideanCLM (v : ι → 𝕜) : Matrix κ ι 𝕜 →L[𝕜] EuclideanSpace 𝕜 κ where
  toFun A := WithLp.toLp 2 (A *ᵥ v)
  map_add' A B := by rw [add_mulVec, WithLp.toLp_add]
  map_smul' c A := by rw [smul_mulVec, WithLp.toLp_smul, RingHom.id_apply]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)

@[simp]
theorem applyEuclideanCLM_apply (v : ι → 𝕜) (A : Matrix κ ι 𝕜) :
    applyEuclideanCLM v A = WithLp.toLp 2 (A *ᵥ v) :=
  (rfl)

end applyEuclideanCLM

namespace specialUnitaryGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The orbit map `g ↦ g • x` of a point `x` of the unit sphere of `EuclideanSpace 𝕜 ι` under the
special unitary group is smooth: read in `EuclideanSpace 𝕜 ι`, it is the linear map `A ↦ A x`
composed with the inclusion of the group into the matrices. -/
theorem contMDiff_smul_unitSphere {m : ℕ} [Fact (finrank ℝ (EuclideanSpace 𝕜 ι) = m + 1)]
    (x : sphere (0 : EuclideanSpace 𝕜 ι) 1) :
    ContMDiff (model ι 𝕜) (𝓡 m) ∞ fun g : specialUnitaryGroup ι 𝕜 ↦ g • x := by
  let L := (applyEuclideanCLM (κ := ι) (WithLp.ofLp (x : EuclideanSpace 𝕜 ι))).restrictScalars ℝ
  have h : ContMDiff (model ι 𝕜) 𝓘(ℝ, EuclideanSpace 𝕜 ι) ∞
      fun g : specialUnitaryGroup ι 𝕜 ↦ L g :=
    L.contDiff.contMDiff.comp contMDiff_val
  have hL (g : specialUnitaryGroup ι 𝕜) : L g = ((g • x : sphere _ 1) : EuclideanSpace 𝕜 ι) :=
    (coe_specialUnitaryGroup_smul_unitSphere g x).symm
  convert h.codRestrict_sphere fun g ↦ hL g ▸ (g • x).property using 1
  ext g : 2
  exact (hL g).symm

end specialUnitaryGroup

end Matrix
