/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Component
public import TauCeti.Geometry.Shimura.ShimuraData.GL2.Topology

/-!
# The connected components of the domain of the `GL₂` datum

The conjugacy class of the `GL₂` datum is homeomorphic to `ℍ^± = ℂ ∖ ℝ`, compatibly with the actions
of `GL₂(ℝ)`. So it has two connected components, the group `GL₂(ℚ)` permutes them transitively, and
the stabilizer of each of them is the group of rational matrices of positive determinant.

## Main declarations

* `TauCeti.Shimura.PureDatum.gl2.connectedComponents_mk_eq_mk_iff`: two points lie in the same
  component exactly when the imaginary parts of the corresponding points of `ℍ^±` have the same
  sign.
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

/-- Two points of the datum `gl2` lie in the same connected component exactly when the imaginary
parts of the corresponding points of `ℍ^±` have the same sign. -/
theorem connectedComponents_mk_eq_mk_iff {x y : gl2.Point} :
    (x : ConnectedComponents gl2.Point) = y ↔
      (0 < (pointEquiv x : ℂ).im ↔ 0 < (pointEquiv y : ℂ).im) := by
  rw [← UpperLowerHalfPlane.connectedComponents_mk_eq_mk_iff, ← coe_pointHomeomorph,
    ← pointHomeomorph.connectedComponentsCongr_mk, ← pointHomeomorph.connectedComponentsCongr_mk,
    pointHomeomorph.connectedComponentsCongr.injective.eq_iff]

/-- The imaginary part of a rational translate is positive exactly when the determinant and the
imaginary part have the same sign. -/
private theorem im_pointEquiv_rational_smul_pos_iff (q : gl2.RationalPoints) (x : gl2.Point) :
    0 < (pointEquiv (q • x) : ℂ).im ↔
      0 < (rationalPointsMulEquiv q).det.val * (pointEquiv x : ℂ).im := by
  rw [rational_smul_def, pointEquiv_smul, UpperLowerHalfPlane.im_smul_pos_iff,
    realPointsMulEquiv_pointsBaseChange]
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
