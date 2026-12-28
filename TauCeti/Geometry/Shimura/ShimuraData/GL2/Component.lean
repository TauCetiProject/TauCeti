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
* `TauCeti.Shimura.PureDatum.gl2.mem_stabilizer_realPoints_connectedComponents_iff` and
  `TauCeti.Shimura.PureDatum.gl2.mem_stabilizer_connectedComponents_iff`: the stabilizers of a
  component in `GL₂(ℝ)` and in `GL₂(ℚ)` are the groups of matrices of positive determinant.
* `GL₂(ℚ)` permutes the components transitively (an instance).

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Example 5.6,
  p. 55.
-/

public section

open CategoryTheory MulAction TensorProduct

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

/-- The bijection of the components of the domain of `gl2` with those of `ℍ^±` is
`GL₂(ℝ)`-equivariant. -/
theorem connectedComponentsCongr_pointHomeomorph_smul
    (g : WithConv (CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj →ₐ[ℝ] ℝ))
    (c : ConnectedComponents gl2.Point) :
    pointHomeomorph.connectedComponentsCongr (g • c) =
      realPointsMulEquiv g • pointHomeomorph.connectedComponentsCongr c := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [ConnectedComponents.smul_mk, pointHomeomorph.connectedComponentsCongr_mk,
    pointHomeomorph.connectedComponentsCongr_mk, coe_pointHomeomorph, pointEquiv_smul,
    ConnectedComponents.smul_mk]

/-- The stabilizer in `GL₂(ℝ)` of a connected component of the domain of `gl2` consists of the
matrices of positive determinant. -/
theorem mem_stabilizer_realPoints_connectedComponents_iff
    {g : WithConv (CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj →ₐ[ℝ] ℝ)}
    {c : ConnectedComponents gl2.Point} :
    g ∈ stabilizer (WithConv (CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj →ₐ[ℝ] ℝ)) c ↔
      0 < (realPointsMulEquiv g).det.val := by
  rw [mem_stabilizer_iff, ← pointHomeomorph.connectedComponentsCongr.injective.eq_iff,
    connectedComponentsCongr_pointHomeomorph_smul, ← mem_stabilizer_iff,
    UpperLowerHalfPlane.mem_stabilizer_connectedComponents_iff]

/-- The stabilizer in `GL₂(ℚ)` of a connected component of the domain of `gl2` consists of the
matrices of positive determinant. -/
theorem mem_stabilizer_connectedComponents_iff {q : gl2.RationalPoints}
    {c : ConnectedComponents gl2.Point} :
    q ∈ stabilizer gl2.RationalPoints c ↔ 0 < (rationalPointsMulEquiv q).det.val := by
  rw [stabilizer_rationalPoints_connectedComponents, Subgroup.mem_comap,
    mem_stabilizer_realPoints_connectedComponents_iff, realPointsMulEquiv_pointsBaseChange]
  simp [Matrix.GeneralLinearGroup.map_det]

/-- The group `GL₂(ℚ)` permutes the connected components of the domain of `gl2` transitively. -/
instance : IsPretransitive gl2.RationalPoints (ConnectedComponents gl2.Point) := by
  refine ⟨fun c d ↦ ?_⟩
  -- Since `GL₂(ℝ)` is transitive, a rational matrix whose determinant has the right sign suffices.
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  obtain ⟨g, rfl⟩ := (isOpenQuotientMap_smul x).surjective y
  suffices ∃ q : gl2.RationalPoints, 0 < (realPointsMulEquiv g).det.val *
      (rationalPointsMulEquiv q).det.val by
    obtain ⟨q, hq⟩ := this
    refine ⟨q, ?_⟩
    rw [rational_smul_connectedComponents_def, ← ConnectedComponents.smul_mk,
      ← inv_smul_eq_iff, smul_smul]
    refine mem_stabilizer_iff.1 (mem_stabilizer_realPoints_connectedComponents_iff.2 ?_)
    rw [map_mul, map_inv, realPointsMulEquiv_pointsBaseChange]
    simpa [Matrix.GeneralLinearGroup.map_det, mul_pos_iff] using hq
  rcases (realPointsMulEquiv g).det.ne_zero.lt_or_gt with hg | hg
  · refine ⟨rationalPointsMulEquiv.symm (.mkOfDetNeZero !![1, 0; 0, -1] (by simp)), ?_⟩
    rw [MulEquiv.apply_symm_apply]
    simpa using hg
  · exact ⟨1, by simpa using hg⟩

end

end TauCeti.Shimura.PureDatum.gl2
