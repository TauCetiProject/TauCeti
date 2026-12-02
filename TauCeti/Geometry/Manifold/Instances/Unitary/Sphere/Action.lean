/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special

import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Smoothness of the actions of the unitary groups on the sphere

The unitary group `unitaryGroup ι 𝕜` and the special unitary group `specialUnitaryGroup ι 𝕜` act on
the unit sphere of `EuclideanSpace 𝕜 ι` by matrix-vector multiplication
(`Matrix.UnitaryGroup.instMulActionUnitSphere`,
`Matrix.instMulActionSpecialUnitaryGroupUnitSphere`); for `𝕜 = ℝ` these are the actions of the
orthogonal and special orthogonal groups. Both actions are smooth for the Lie group structures of
the groups and the manifold structure of the sphere:

* the action of `unitaryGroup ι 𝕜` is jointly smooth
  (`Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`): read in the ambient spaces, it is the real
  bilinear map `(A, v) ↦ A v` (`Matrix.mulVecBilin`) restricted to the group and the sphere;
* for each point `x` of the sphere, the orbit map `g ↦ g • x` of `specialUnitaryGroup ι 𝕜` is
  smooth (`Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`): read in the ambient space, it is
  the linear map `A ↦ A x` (`Matrix.applyEuclideanCLM`) composed with the inclusion of the group
  into the matrices.

## Main results

* `Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`: the unitary group acts smoothly on the unit
  sphere.
* `Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`: the orbit map `g ↦ g • x` of a point of
  the unit sphere under the special unitary group is smooth.
-/

public section

open Metric Module
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace Matrix

section UnitaryGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **The unitary group acts smoothly on the unit sphere** of `EuclideanSpace 𝕜 ι`: read in the
ambient spaces, the action is the real bilinear map `(A, v) ↦ A v` restricted to the unitary
matrices and the unit vectors. -/
instance UnitaryGroup.instContMDiffSMulUnitSphere {m : ℕ}
    [Fact (finrank ℝ (EuclideanSpace 𝕜 ι) = m + 1)] {k : ℕ∞ω} [ENat.LEInfty k] :
    ContMDiffSMul (Unitary.model (Matrix ι ι 𝕜)) (𝓡 m) k (unitaryGroup ι 𝕜)
      (sphere (0 : EuclideanSpace 𝕜 ι) 1) where
  contMDiff_smul := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ 𝕜)
    have hB := ((Matrix.mulVecBilin ℝ ℝ : Matrix ι ι 𝕜 →ₗ[ℝ] (ι → 𝕜) →ₗ[ℝ] (ι → 𝕜))
      |>.toContinuousBilinearMap.isBoundedBilinearMap.contDiff (n := k)).contMDiff
    have h : ContMDiff ((Unitary.model (Matrix ι ι 𝕜)).prod (𝓡 m)) 𝓘(ℝ, EuclideanSpace 𝕜 ι) k
        fun p : unitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦
          ((p.1 • p.2 : sphere (0 : EuclideanSpace 𝕜 ι) 1) : EuclideanSpace 𝕜 ι) := by
      refine ((e.symm.contDiff.contMDiff (n := k)).comp (hB.comp
        ((((Unitary.contMDiff_val (R := Matrix ι ι 𝕜)).of_le ENat.LEInfty.out).comp contMDiff_fst)
          |>.prodMk_space (e.contDiff.contMDiff.comp
            ((contMDiff_coe_sphere (n := m)).comp contMDiff_snd))))).congr fun p ↦ ?_
      simp [e, UnitaryGroup.coe_smul_unitSphere, PiLp.coe_continuousLinearEquiv,
        PiLp.coe_symm_continuousLinearEquiv]
    exact (h.codRestrict_sphere fun p ↦ (p.1 • p.2).property).congr fun p ↦ rfl

end UnitaryGroup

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

end Matrix
