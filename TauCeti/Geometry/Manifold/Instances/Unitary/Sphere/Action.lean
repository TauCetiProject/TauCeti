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

The unitary group `unitaryGroup ι 𝕜` acts on the unit sphere of `EuclideanSpace 𝕜 ι` by
matrix-vector multiplication (`Matrix.UnitaryGroup.instMulActionUnitSphere`). This action is jointly
smooth for the Lie group structure of the group and the manifold structure of the sphere
(`Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`): read in the ambient space, it is the bilinear
map `(A, x) ↦ A x` composed with the inclusions of the group into the matrices and of the sphere
into `EuclideanSpace 𝕜 ι`.

The special unitary group `specialUnitaryGroup ι 𝕜` acts on the unit sphere of `EuclideanSpace 𝕜 ι`
by matrix-vector multiplication (`Matrix.instMulActionSpecialUnitaryGroupUnitSphere`); for `𝕜 = ℝ`
this is the action of the special orthogonal group. This action is jointly smooth as well
(`Matrix.specialUnitaryGroup.instContMDiffSMulUnitSphere`): in the coordinates `ι → 𝕜` it is the
smooth action `(A, v) ↦ A *ᵥ v` of the matrices on column vectors
(`Matrix.instContMDiffSMulMulVec`). In particular every orbit map `g ↦ g • x` is smooth
(`ContMDiffSMul.contMDiff_smul_const`).

## Main results

* `Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`: the action of the unitary group on the unit
  sphere is smooth.
* `Matrix.specialUnitaryGroup.instContMDiffSMulUnitSphere`: the action of the special unitary group
  on the unit sphere is smooth.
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
    -- Read in `EuclideanSpace 𝕜 ι`, the action is the smooth action `(A, v) ↦ A *ᵥ v` of the
    -- matrices on column vectors (`Matrix.instContMDiffSMulMulVec`).
    have hto : ContDiff ℝ ∞ (WithLp.toLp 2 : (ι → 𝕜) → EuclideanSpace 𝕜 ι) :=
      (((EuclideanSpace.equiv ι 𝕜).symm : (ι → 𝕜) →L[𝕜] EuclideanSpace 𝕜 ι).restrictScalars
        ℝ).contDiff
    have hof : ContDiff ℝ ∞ (WithLp.ofLp : EuclideanSpace 𝕜 ι → ι → 𝕜) :=
      ((EuclideanSpace.equiv ι 𝕜 : EuclideanSpace 𝕜 ι →L[𝕜] ι → 𝕜).restrictScalars ℝ).contDiff
    have h : ContMDiff ((Unitary.model (Matrix ι ι 𝕜)).prod (𝓡 m)) 𝓘(ℝ, EuclideanSpace 𝕜 ι) ∞
        fun p : unitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦
          WithLp.toLp 2 ((p.1 : Matrix ι ι 𝕜) *ᵥ WithLp.ofLp (p.2 : EuclideanSpace 𝕜 ι)) :=
      hto.contMDiff.comp ((Unitary.contMDiff_val.comp contMDiff_fst).smul
        (hof.comp_contMDiff ((contMDiff_coe_sphere (n := m)).comp contMDiff_snd)))
    have hcoe (p : unitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1) :
        WithLp.toLp 2 ((p.1 : Matrix ι ι 𝕜) *ᵥ WithLp.ofLp (p.2 : EuclideanSpace 𝕜 ι)) =
          ((p.1 • p.2 : sphere (0 : EuclideanSpace 𝕜 ι) 1) : EuclideanSpace 𝕜 ι) := by
      simp
    refine (h.codRestrict_sphere fun p ↦ ?_).congr fun p ↦ Subtype.ext (hcoe p).symm
    exact hcoe p ▸ (p.1 • p.2).property

end UnitaryGroup

namespace specialUnitaryGroup

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The action of the special unitary group on the unit sphere of `EuclideanSpace 𝕜 ι` is jointly
smooth: read in the coordinates `ι → 𝕜`, it is the smooth action `(g, v) ↦ g *ᵥ v` of the group on
column vectors, which takes values in the sphere. -/
instance instContMDiffSMulUnitSphere {m : ℕ} [Fact (finrank ℝ (EuclideanSpace 𝕜 ι) = m + 1)] :
    ContMDiffSMul (model ι 𝕜) (𝓡 m) ∞ (specialUnitaryGroup ι 𝕜)
      (sphere (0 : EuclideanSpace 𝕜 ι) 1) where
  contMDiff_smul := by
    -- The coordinates `EuclideanSpace 𝕜 ι ≃ (ι → 𝕜)`, as a real linear equivalence.
    let e : EuclideanSpace 𝕜 ι ≃L[ℝ] (ι → 𝕜) := PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ 𝕜
    have hfun : (fun p : specialUnitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦
        ((p.1 • p.2 : sphere (0 : EuclideanSpace 𝕜 ι) 1) : EuclideanSpace 𝕜 ι)) =
          e.symm ∘ fun p ↦ p.1 • e p.2 := by
      funext p
      rw [coe_specialUnitaryGroup_smul_unitSphere, Function.comp_apply, Submonoid.smul_def,
        Matrix.smul_eq_mulVec, PiLp.coe_symm_continuousLinearEquiv,
        PiLp.coe_continuousLinearEquiv]
    have h : ContMDiff ((model ι 𝕜).prod (𝓡 m)) 𝓘(ℝ, EuclideanSpace 𝕜 ι) ∞
        fun p : specialUnitaryGroup ι 𝕜 × sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦
          ((p.1 • p.2 : sphere (0 : EuclideanSpace 𝕜 ι) 1) : EuclideanSpace 𝕜 ι) := by
      rw [hfun]
      exact e.symm.contDiff.contMDiff.comp
        ((ContMDiffSMul.contMDiff_smul (I := model ι 𝕜) (I' := 𝓘(ℝ, ι → 𝕜)) (n := ∞)
          (G := specialUnitaryGroup ι 𝕜) (M := ι → 𝕜)).comp (contMDiff_fst.prodMk
            ((e.contDiff.contMDiff.comp contMDiff_coe_sphere).comp contMDiff_snd)))
    exact h.codRestrict_sphere fun p ↦ (p.1 • p.2).property

end specialUnitaryGroup

end Matrix
