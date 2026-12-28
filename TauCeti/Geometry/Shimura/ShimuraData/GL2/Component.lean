/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Component
public import TauCeti.Geometry.Shimura.ShimuraData.GL2
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# The connected components of the domain of the `GL₂` datum

The conjugacy class of the `GL₂` datum is homeomorphic to `ℍ^± = ℂ ∖ ℝ`, compatibly with the actions
of `GL₂(ℝ)`. So it has two connected components, the group `GL₂(ℚ)` permutes them transitively, and
the stabilizer of each of them is the group of rational matrices of positive determinant.

## Main declarations

* `TauCeti.Shimura.PureDatum.gl2.pointHomeomorph`: the bijection
  `TauCeti.Shimura.PureDatum.gl2.pointEquiv` with `ℍ^±` is a homeomorphism.
* `TauCeti.Shimura.PureDatum.gl2.connectedComponents_mk_eq_mk_iff`: two points lie in the same
  component exactly when the imaginary parts of the corresponding points of `ℍ^±` have the same
  sign.
* `TauCeti.Shimura.PureDatum.gl2.rationalPointsMulEquiv`: the rational points of the group are
  `GL₂(ℚ)`.
* `TauCeti.Shimura.PureDatum.gl2.mem_stabilizer_connectedComponents_iff`: the stabilizer of a
  component in `GL₂(ℚ)` is the group of matrices of positive determinant.
* `GL₂(ℚ)` permutes the components transitively (an instance).

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Example 5.6,
  p. 55.
-/

public section

open CategoryTheory TensorProduct

open scoped MatrixGroups TauCeti.PointTopology

namespace TauCeti.Shimura.PureDatum.gl2

noncomputable section

/-- Reading a real point of the group of `gl2` as a matrix, as an isomorphism of topological
groups. -/
private def realPointsContinuousMulEquiv :
    WithConv (CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj →ₐ[ℝ] ℝ) ≃ₜ* GL (Fin 2) ℝ :=
  (PointTopology.baseChangePointsContinuousMulEquiv (k := ℚ) (K := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℚ 2) (R := ℝ)).symm.trans
      (GeneralLinear.pointsContinuousMulEquiv 2)

private theorem realPointsContinuousMulEquiv_apply
    (g : WithConv (CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj →ₐ[ℝ] ℝ)) :
    realPointsContinuousMulEquiv g = realPointsMulEquiv g := by
  refine Units.ext (Matrix.ext fun i j ↦ Eq.trans ?_ (realPointsMulEquiv_apply g i j).symm)
  rw [GeneralLinear.genericMatrix_apply]
  refine (congrArg (fun M : GL (Fin 2) ℝ ↦ M i j)
    ((GeneralLinear.pointsContinuousMulEquiv_apply 2 _).trans
      (GeneralLinear.pointsMulEquiv_apply 2 _))).trans
    ((GeneralLinear.pointToGeneralLinear_apply ..).trans ?_)
  exact (AlgHom.congr_fun (congrArg WithConv.ofConv
    (PointTopology.baseChangePointsContinuousMulEquiv_symm_apply _)) _).trans
      (AlgHom.baseChangePointsMulEquiv_symm_apply ..)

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

/-- Two points of the datum `gl2` lie in the same connected component exactly when the imaginary
parts of the corresponding points of `ℍ^±` have the same sign. -/
theorem connectedComponents_mk_eq_mk_iff {x y : gl2.Point} :
    (x : ConnectedComponents gl2.Point) = y ↔
      (0 < (pointEquiv x : ℂ).im ↔ 0 < (pointEquiv y : ℂ).im) := by
  rw [← UpperLowerHalfPlane.connectedComponents_mk_eq_mk_iff, ← coe_pointHomeomorph]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Continuous.connectedComponentsMap_mk] using
      congrArg pointHomeomorph.continuous.connectedComponentsMap h
  · simpa only [Continuous.connectedComponentsMap_mk, Homeomorph.symm_apply_apply] using
      congrArg pointHomeomorph.symm.continuous.connectedComponentsMap h

/-- The rational points of the group of `gl2` are the invertible rational matrices. -/
def rationalPointsMulEquiv : gl2.RationalPoints ≃* GL (Fin 2) ℚ :=
  GeneralLinear.pointsMulEquiv 2

/-- The matrix of a rational point of the group of `gl2` consists of its values at the entries of
the generic rational matrix. -/
theorem rationalPointsMulEquiv_apply (q : gl2.RationalPoints) (i j : Fin 2) :
    rationalPointsMulEquiv q i j = q.ofConv (GeneralLinear.genericMatrix ℚ 2 i j) := by
  rw [GeneralLinear.genericMatrix_apply]
  exact (congrArg (fun M : GL (Fin 2) ℚ ↦ M i j) (GeneralLinear.pointsMulEquiv_apply 2 _)).trans
    (GeneralLinear.pointToGeneralLinear_apply ..)

/-- The real matrix of a rational point of the group of `gl2` is its rational matrix. -/
theorem realPointsMulEquiv_pointsBaseChange (q : gl2.RationalPoints) :
    realPointsMulEquiv (AlgHom.pointsBaseChange (A := gl2.G.obj.obj) ℝ q) =
      (rationalPointsMulEquiv q).map (algebraMap ℚ ℝ) := by
  refine Units.ext (Matrix.ext fun i j ↦ (realPointsMulEquiv_apply _ i j).trans ?_)
  refine (AlgHom.pointsBaseChange_apply_tmul ..).trans ?_
  rw [one_mul]
  exact congrArg (algebraMap ℚ ℝ) (rationalPointsMulEquiv_apply q i j).symm

/-- The imaginary part of a rational translate is positive exactly when the determinant and the
imaginary part have the same sign. -/
private theorem im_pointEquiv_rational_smul_pos_iff (q : gl2.RationalPoints) (x : gl2.Point) :
    0 < (pointEquiv (q • x) : ℂ).im ↔
      0 < (rationalPointsMulEquiv q).det.val * (pointEquiv x : ℂ).im := by
  rw [rational_smul_def]
  refine (iff_of_eq (congrArg (fun z : UpperLowerHalfPlane ↦ 0 < (z : ℂ).im)
    (pointEquiv_smul _ x))).trans ?_
  rw [UpperLowerHalfPlane.im_smul_pos_iff, realPointsMulEquiv_pointsBaseChange]
  simp [Matrix.GeneralLinearGroup.map_det]

/-- The stabilizer in `GL₂(ℚ)` of a connected component of the domain of `gl2` consists of the
matrices of positive determinant. -/
theorem mem_stabilizer_connectedComponents_iff {q : gl2.RationalPoints}
    {c : ConnectedComponents gl2.Point} : q ∈ MulAction.stabilizer gl2.RationalPoints c ↔
      0 < (rationalPointsMulEquiv q).det.val := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [MulAction.mem_stabilizer_iff, ConnectedComponents.smul_mk, connectedComponents_mk_eq_mk_iff,
    im_pointEquiv_rational_smul_pos_iff]
  have hdet := (rationalPointsMulEquiv q).det.ne_zero.lt_or_gt
  have hx := (pointEquiv x).im_ne_zero.lt_or_gt
  have hpos := mul_pos_iff (a := ((rationalPointsMulEquiv q).det.val : ℝ))
    (b := (pointEquiv x : ℂ).im)
  rw [Rat.cast_pos, Rat.cast_lt_zero] at hpos
  grind

/-- The group `GL₂(ℚ)` permutes the connected components of the domain of `gl2` transitively. -/
instance : MulAction.IsPretransitive gl2.RationalPoints (ConnectedComponents gl2.Point) := by
  -- The matrix `diag(1, -1)` exchanges the two components.
  let q := rationalPointsMulEquiv.symm (.mkOfDetNeZero !![1, 0; 0, -1] (by simp))
  have hq : (rationalPointsMulEquiv q).det.val = -1 := by
    rw [MulEquiv.apply_symm_apply]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  refine ⟨fun c d ↦ ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  by_cases h : (x : ConnectedComponents gl2.Point) = y
  · exact ⟨1, by rwa [one_smul]⟩
  · refine ⟨q, ?_⟩
    rw [connectedComponents_mk_eq_mk_iff] at h
    rw [ConnectedComponents.smul_mk, connectedComponents_mk_eq_mk_iff,
      im_pointEquiv_rational_smul_pos_iff, hq, Rat.cast_neg, Rat.cast_one, neg_one_mul, neg_pos]
    have := (pointEquiv x).im_ne_zero.lt_or_gt
    grind

end

end TauCeti.Shimura.PureDatum.gl2
