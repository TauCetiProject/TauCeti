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
this is the action of the special orthogonal group. The action is jointly smooth for the Lie group
structure of the group and the manifold structure of the sphere
(`Matrix.specialUnitaryGroup.instContMDiffSMulUnitSphere`): in the coordinates `ι → 𝕜` it is the
smooth action `(A, v) ↦ A *ᵥ v` of the matrices on column vectors
(`Matrix.instContMDiffSMulMulVec`). In particular every orbit map `g ↦ g • x` is smooth
(`ContMDiffSMul.contMDiff_smul_const`).

## Main results

* `Matrix.specialUnitaryGroup.instContMDiffSMulUnitSphere`: the action on the unit sphere is
  jointly smooth.
-/

public section

open Metric Module
open scoped ContDiff Manifold

namespace Matrix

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
