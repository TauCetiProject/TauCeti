/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Smoothness of the actions of the unitary groups on the sphere

The special unitary group `specialUnitaryGroup ι 𝕜` acts on the unit sphere of `EuclideanSpace 𝕜 ι`
by matrix-vector multiplication (`Matrix.instMulActionSpecialUnitaryGroupUnitSphere`); for `𝕜 = ℝ`
this is the action of the special orthogonal group. For each point `x` of the sphere, the orbit
map `g ↦ g • x` is smooth for the Lie group structure of the group and the manifold structure of
the sphere (`Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`): read in the ambient space, it
is the linear map `A ↦ A x` (`Matrix.applyEuclideanCLM`) composed with the inclusion of the group
into the matrices.

The unitary group `unitaryGroup ι 𝕜 = unitary (Matrix ι ι 𝕜)`, with its native Lie group structure,
acts on the same sphere through the linear isometries of its elements,
`A • x = Matrix.UnitaryGroup.toLinearIsometryEquiv A • x`. This action is jointly smooth
(`Matrix.UnitaryGroup.contMDiff_toLinearIsometryEquiv_smul_unitSphere`): read in the ambient space,
it is the smooth action `(A, v) ↦ A *ᵥ v` of the matrices on column vectors
(`Matrix.instContMDiffSMulMulVec`), restricted to the unitary matrices and to the sphere. In
particular each orbit map `A ↦ A • x` is smooth
(`Matrix.UnitaryGroup.contMDiff_toLinearIsometryEquiv_smul_unitSphere_const`).

## Main results

* `Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`: the orbit map `g ↦ g • x` of a point of
  the unit sphere is smooth.
* `Matrix.UnitaryGroup.contMDiff_toLinearIsometryEquiv_smul_unitSphere`: the action of the unitary
  group on the unit sphere is jointly smooth.
* `Matrix.UnitaryGroup.contMDiff_toLinearIsometryEquiv_smul_unitSphere_const`: its orbit maps are
  smooth.
-/

public section

open Metric Module
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace Matrix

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
    (applyEuclideanCLM_apply _ _).trans (coe_specialUnitaryGroup_smul_unitSphere g x).symm
  convert h.codRestrict_sphere fun g ↦ hL g ▸ (g • x).property using 1
  ext g : 2
  exact (hL g).symm

end specialUnitaryGroup

namespace UnitaryGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {m : ℕ}
  [Fact (finrank ℝ (EuclideanSpace 𝕜 ι) = m + 1)]

/-- **The unitary group acts smoothly on the unit sphere.** The action
`(A, x) ↦ A • x` of `unitaryGroup ι 𝕜` on the unit sphere of `EuclideanSpace 𝕜 ι`, through the
linear isometries of unitary matrices, is jointly smooth: read in the coordinates `ι → 𝕜`, it is
the smooth action of the matrices on column vectors, restricted to the unitary matrices and to the
sphere. -/
theorem contMDiff_toLinearIsometryEquiv_smul_unitSphere :
    ContMDiff ((Unitary.model (Matrix ι ι 𝕜)).prod (𝓡 m)) (𝓡 m) ∞
      fun p : unitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦
        toLinearIsometryEquiv p.1 • p.2 := by
  -- Read in `ι → 𝕜`, the action is the smooth action of the unitary matrices on column vectors.
  have hx : ContMDiff ((Unitary.model (Matrix ι ι 𝕜)).prod (𝓡 m)) 𝓘(ℝ, ι → 𝕜) ∞
      fun p : unitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦
        WithLp.ofLp (p.2 : EuclideanSpace 𝕜 ι) :=
    (PiLp.contDiff_ofLp).contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd)
  have h : ContMDiff ((Unitary.model (Matrix ι ι 𝕜)).prod (𝓡 m)) 𝓘(ℝ, EuclideanSpace 𝕜 ι) ∞
      fun p : unitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦
        WithLp.toLp 2 (p.1 • WithLp.ofLp (p.2 : EuclideanSpace 𝕜 ι)) :=
    (PiLp.contDiff_toLp).contMDiff.comp (contMDiff_fst.smul hx)
  have hL (p : unitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1) :
      WithLp.toLp 2 (p.1 • WithLp.ofLp (p.2 : EuclideanSpace 𝕜 ι)) =
        ((toLinearIsometryEquiv p.1 • p.2 : sphere _ 1) : EuclideanSpace 𝕜 ι) := by
    simp [Submonoid.smul_def, smul_eq_mulVec]
  convert h.codRestrict_sphere fun p ↦ hL p ▸ (toLinearIsometryEquiv p.1 • p.2).property using 1
  ext p : 2
  exact (hL p).symm

/-- The orbit map `A ↦ A • x` of a point `x` of the unit sphere under the unitary group, acting
through the linear isometries of unitary matrices, is smooth. -/
theorem contMDiff_toLinearIsometryEquiv_smul_unitSphere_const
    (x : sphere (0 : EuclideanSpace 𝕜 ι) 1) :
    ContMDiff (Unitary.model (Matrix ι ι 𝕜)) (𝓡 m) ∞
      fun A : unitaryGroup ι 𝕜 ↦ toLinearIsometryEquiv A • x :=
  contMDiff_toLinearIsometryEquiv_smul_unitSphere.comp (contMDiff_id.prodMk contMDiff_const)

end UnitaryGroup

end Matrix
