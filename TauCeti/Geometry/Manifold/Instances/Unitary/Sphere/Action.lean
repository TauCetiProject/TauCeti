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

The unitary group `unitaryGroup ι 𝕜` acts on the unit sphere of `EuclideanSpace 𝕜 ι` by
matrix-vector multiplication (`Matrix.UnitaryGroup.instMulActionUnitSphere`). This action is jointly
smooth for the Lie group structure of the group and the manifold structure of the sphere
(`Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`): read in the ambient space, it is the bilinear
map `(A, x) ↦ A x` composed with the inclusions of the group into the matrices and of the sphere
into `EuclideanSpace 𝕜 ι`.

The special unitary group `specialUnitaryGroup ι 𝕜` acts on the unit sphere of `EuclideanSpace 𝕜 ι`
by matrix-vector multiplication (`Matrix.instMulActionSpecialUnitaryGroupUnitSphere`); for `𝕜 = ℝ`
this is the action of the special orthogonal group. For each point `x` of the sphere, the orbit
map `g ↦ g • x` is smooth for the Lie group structure of the group and the manifold structure of
the sphere (`Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`): read in the ambient space, it
is the linear map `A ↦ A x` (`Matrix.applyEuclideanCLM`) composed with the inclusion of the group
into the matrices.

## Main results

* `Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`: the action of the unitary group on the unit
  sphere is smooth.
* `Matrix.specialUnitaryGroup.contMDiff_smul_unitSphere`: the orbit map `g ↦ g • x` of a point of
  the unit sphere is smooth.
-/

public section

open Metric Module
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace Matrix

namespace UnitaryGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **The unitary group acts smoothly on the unit sphere.** The action
`(A, x) ↦ A • x` of `unitaryGroup ι 𝕜` on the unit sphere of `EuclideanSpace 𝕜 ι` is smooth: read in
`EuclideanSpace 𝕜 ι`, it is the bilinear map `(A, x) ↦ A x` composed with the inclusions of the
group into the matrices and of the sphere into the ambient space. -/
instance instContMDiffSMulUnitSphere {m : ℕ} [Fact (finrank ℝ (EuclideanSpace 𝕜 ι) = m + 1)] :
    ContMDiffSMul (Unitary.model (Matrix ι ι 𝕜)) (𝓡 m) ∞ (unitaryGroup ι 𝕜)
      (sphere (0 : EuclideanSpace 𝕜 ι) 1) where
  contMDiff_smul := by
    -- Read in `EuclideanSpace 𝕜 ι`, the action is the real bilinear map `(A, v) ↦ A *ᵥ v`.
    have hB : ContDiff ℝ ∞ fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦ p.1 *ᵥ p.2 :=
      (mulVecBilin ℝ ℝ : Matrix ι ι 𝕜 →ₗ[ℝ] (ι → 𝕜) →ₗ[ℝ] (ι → 𝕜))
        |>.toContinuousBilinearMap.isBoundedBilinearMap.contDiff
    have hto : ContDiff ℝ ∞ (WithLp.toLp 2 : (ι → 𝕜) → EuclideanSpace 𝕜 ι) :=
      (((EuclideanSpace.equiv ι 𝕜).symm : (ι → 𝕜) →L[𝕜] EuclideanSpace 𝕜 ι).restrictScalars
        ℝ).contDiff
    have hof : ContDiff ℝ ∞ (WithLp.ofLp : EuclideanSpace 𝕜 ι → ι → 𝕜) :=
      ((EuclideanSpace.equiv ι 𝕜 : EuclideanSpace 𝕜 ι →L[𝕜] ι → 𝕜).restrictScalars ℝ).contDiff
    have h : ContMDiff ((Unitary.model (Matrix ι ι 𝕜)).prod (𝓡 m)) 𝓘(ℝ, EuclideanSpace 𝕜 ι) ∞
        fun p : unitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦
          WithLp.toLp 2 ((p.1 : Matrix ι ι 𝕜) *ᵥ WithLp.ofLp (p.2 : EuclideanSpace 𝕜 ι)) :=
      (hto.comp hB).comp_contMDiff ((Unitary.contMDiff_val.comp contMDiff_fst).prodMk_space
        (hof.comp_contMDiff ((contMDiff_coe_sphere (n := m)).comp contMDiff_snd)))
    have hcoe (p : unitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1) :
        WithLp.toLp 2 ((p.1 : Matrix ι ι 𝕜) *ᵥ WithLp.ofLp (p.2 : EuclideanSpace 𝕜 ι)) =
          ((p.1 • p.2 : sphere (0 : EuclideanSpace 𝕜 ι) 1) : EuclideanSpace 𝕜 ι) := by
      simp
    refine (h.codRestrict_sphere fun p ↦ ?_).congr fun p ↦ Subtype.ext (hcoe p).symm
    exact hcoe p ▸ (p.1 • p.2).property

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
