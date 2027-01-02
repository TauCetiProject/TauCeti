/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.GL2.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.PointTopology
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# The topology of the points of the `GL₂` datum

The real points of the group of the `GL₂` datum are `GL₂(ℝ)` as a topological group. The conjugacy
class of the datum, with its topology as a homogeneous space of the real points, is homeomorphic to
`ℍ^± = ℂ ∖ ℝ`.

## Main definitions

* `TauCeti.Shimura.PureDatum.gl2.realPointsContinuousMulEquiv`: the isomorphism
  `TauCeti.Shimura.PureDatum.gl2.realPointsMulEquiv` with `GL₂(ℝ)`, as an isomorphism of
  topological groups.
* `TauCeti.Shimura.PureDatum.gl2.pointHomeomorph`: the bijection
  `TauCeti.Shimura.PureDatum.gl2.pointEquiv` with `ℍ^±`, as a homeomorphism.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Example 5.6,
  p. 55.
-/

public section

open scoped MatrixGroups TauCeti.PointTopology

namespace TauCeti.Shimura.PureDatum.gl2

noncomputable section

/-- Reading a real point of the group of `gl2` as a matrix, as an isomorphism of topological
groups. -/
def realPointsContinuousMulEquiv :
    WithConv (CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj →ₐ[ℝ] ℝ) ≃ₜ* GL (Fin 2) ℝ :=
  (PointTopology.baseChangePointsContinuousMulEquiv (k := ℚ) (K := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℚ 2) (R := ℝ)).symm.trans
      (GeneralLinear.pointsContinuousMulEquiv 2)

/-- The isomorphism of topological groups with `GL₂(ℝ)` is
`TauCeti.Shimura.PureDatum.gl2.realPointsMulEquiv`. -/
@[simp]
theorem realPointsContinuousMulEquiv_apply
    (g : WithConv (CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj →ₐ[ℝ] ℝ)) :
    realPointsContinuousMulEquiv g = realPointsMulEquiv g :=
  -- The group of `gl2` is by definition the coordinate Hopf algebra of `GL₂`.
  (GeneralLinear.pointsContinuousMulEquiv_apply 2 _).trans <|
    (congrArg (GeneralLinear.pointsMulEquiv 2)
      (PointTopology.baseChangePointsContinuousMulEquiv_symm_apply _)).trans
        (realPointsMulEquiv_def g).symm

/-- The inverse of the isomorphism of topological groups with `GL₂(ℝ)` is the inverse of
`TauCeti.Shimura.PureDatum.gl2.realPointsMulEquiv`. -/
@[simp]
theorem realPointsContinuousMulEquiv_symm_apply (g : GL (Fin 2) ℝ) :
    realPointsContinuousMulEquiv.symm g = realPointsMulEquiv.symm g := by
  rw [ContinuousMulEquiv.symm_apply_eq, realPointsContinuousMulEquiv_apply,
    MulEquiv.apply_symm_apply]

/-- **The points of the datum `gl2` are homeomorphic to `ℍ^± = ℂ ∖ ℝ`**, through
`TauCeti.Shimura.PureDatum.gl2.pointEquiv`. -/
def pointHomeomorph : gl2.Point ≃ₜ UpperLowerHalfPlane where
  toEquiv := pointEquiv
  continuous_toFun := by
    refine (PureDatum.isOpenQuotientMap_smul point).isQuotientMap.continuous_iff.2 ?_
    refine ((UpperLowerHalfPlane.continuous_smul_left .I).comp
      (map_continuous realPointsContinuousMulEquiv)).congr fun g ↦ ?_
    simp only [Function.comp_apply, Equiv.toFun_as_coe]
    rw [pointEquiv_smul, pointEquiv_point, realPointsContinuousMulEquiv_apply]
  continuous_invFun := by
    refine ((PureDatum.isOpenQuotientMap_smul point).continuous.comp
      ((map_continuous realPointsContinuousMulEquiv.symm).comp
        UpperLowerHalfPlane.continuous_sectionGL)).congr fun z ↦ ?_
    simp only [Function.comp_apply, Equiv.invFun_as_coe]
    rw [Equiv.eq_symm_apply, pointEquiv_smul, pointEquiv_point,
      ← realPointsContinuousMulEquiv_apply, ContinuousMulEquiv.apply_symm_apply,
      UpperLowerHalfPlane.sectionGL_smul_I]

/-- The homeomorphism with `ℍ^±` is the bijection `TauCeti.Shimura.PureDatum.gl2.pointEquiv`. -/
@[simp]
theorem coe_pointHomeomorph : ⇑pointHomeomorph = pointEquiv :=
  (rfl)

/-- The inverse of the homeomorphism with `ℍ^±` is the inverse of
`TauCeti.Shimura.PureDatum.gl2.pointEquiv`. -/
@[simp]
theorem coe_pointHomeomorph_symm : ⇑pointHomeomorph.symm = pointEquiv.symm :=
  (rfl)

end

end TauCeti.Shimura.PureDatum.gl2
