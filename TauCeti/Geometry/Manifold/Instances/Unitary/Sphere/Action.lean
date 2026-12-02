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
# Smoothness of the actions of the unitary groups on the sphere

The unitary group `unitaryGroup ι 𝕜` acts on the unit sphere of `EuclideanSpace 𝕜 ι` through its
linear isometries `Matrix.UnitaryGroup.toLinearIsometryEquiv`. For each point `x` of the sphere,
the orbit map `A ↦ A x` is smooth for the Lie group structure of the group and the manifold
structure of the sphere (`Matrix.UnitaryGroup.contMDiff_toLinearIsometryEquiv_smul_unitSphere`):
read in the ambient space, it is the linear map `M ↦ M x` (`Matrix.applyEuclideanCLM`) composed
with the inclusion of the group into the matrices. The special unitary group
`specialUnitaryGroup ι 𝕜` acts as a subgroup (`Matrix.instMulActionSpecialUnitaryGroupUnitSphere`);
for `𝕜 = ℝ` this is the action of the special orthogonal group. Its orbit maps `g ↦ g • x` are
smooth as well (`Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`), being those of the unitary
group composed with the smooth inclusion.

## Main results

* `Matrix.UnitaryGroup.contMDiff_toLinearIsometryEquiv_smul_unitSphere`: the orbit map
  `A ↦ A x` of a point of the unit sphere under the unitary group is smooth.
* `Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`: the orbit map `g ↦ g • x` of a point of
  the unit sphere under the special unitary group is smooth.
-/

public section

open Metric Module
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace Matrix

namespace UnitaryGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The orbit map `A ↦ A x` of a point `x` of the unit sphere of `EuclideanSpace 𝕜 ι` under the
unitary group, acting by its linear isometries, is smooth: read in `EuclideanSpace 𝕜 ι`, it is the
linear map `M ↦ M x` composed with the inclusion of the group into the matrices. -/
theorem contMDiff_toLinearIsometryEquiv_smul_unitSphere {m : ℕ}
    [Fact (finrank ℝ (EuclideanSpace 𝕜 ι) = m + 1)] (x : sphere (0 : EuclideanSpace 𝕜 ι) 1) :
    ContMDiff (Unitary.model (Matrix ι ι 𝕜)) (𝓡 m) ∞
      fun A : unitaryGroup ι 𝕜 ↦ toLinearIsometryEquiv A • x := by
  let L := (applyEuclideanCLM (κ := ι) (WithLp.ofLp (x : EuclideanSpace 𝕜 ι))).restrictScalars ℝ
  have h : ContMDiff (Unitary.model (Matrix ι ι 𝕜)) 𝓘(ℝ, EuclideanSpace 𝕜 ι) ∞
      fun A : unitaryGroup ι 𝕜 ↦ L A :=
    L.contDiff.contMDiff.comp Unitary.contMDiff_val
  have hL (A : unitaryGroup ι 𝕜) :
      L A = ((toLinearIsometryEquiv A • x : sphere _ 1) : EuclideanSpace 𝕜 ι) := by
    simp [L]
  convert h.codRestrict_sphere fun A ↦ hL A ▸ (toLinearIsometryEquiv A • x).property using 1
  ext A : 2
  exact (hL A).symm

end UnitaryGroup

namespace specialUnitaryGroup

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The orbit map `g ↦ g • x` of a point `x` of the unit sphere of `EuclideanSpace 𝕜 ι` under the
special unitary group is smooth: it is the orbit map of the unitary group
(`Matrix.UnitaryGroup.contMDiff_toLinearIsometryEquiv_smul_unitSphere`) composed with the smooth
inclusion of the special unitary group into the unitary group. -/
theorem contMDiff_smul_unitSphere {m : ℕ} [Fact (finrank ℝ (EuclideanSpace 𝕜 ι) = m + 1)]
    (x : sphere (0 : EuclideanSpace 𝕜 ι) 1) :
    ContMDiff (model ι 𝕜) (𝓡 m) ∞ fun g : specialUnitaryGroup ι 𝕜 ↦ g • x :=
  (UnitaryGroup.contMDiff_toLinearIsometryEquiv_smul_unitSphere x).comp
    isSmoothEmbedding_inclusion_unitaryGroup.contMDiff

end specialUnitaryGroup

end Matrix
