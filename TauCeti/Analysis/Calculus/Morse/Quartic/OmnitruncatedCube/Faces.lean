/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.OmnitruncatedCube.Basic
public import TauCeti.Analysis.Calculus.Morse.Quartic.UnstableCell.Faces
import TauCeti.Data.SignType.Basic

/-!
# The faces of the omnitruncated cube are labelled by the breaks

The compactified unstable cell of the origin for the Euclidean quartic on `ι → ℝ`
(`TauCeti.quarticCompactifiedCell`) consists of the half-trajectories from the origin, with the
broken ones. The truncation map identifies it with the omnitruncated cube
(`TauCeti.quarticCompactifiedCellHomeomorphOmnitruncatedCube`). The faces of the compactified cell
are the points `TauCeti.quarticCellFace r` broken at the critical points `r`, the sign vectors
(`TauCeti.Analysis.Calculus.Morse.Quartic.UnstableCell.Faces`). This file matches them with the
faces of the omnitruncated cube.

Under the truncation map the face of `r` corresponds to the face
`∑ i, r i * a i = k (2 n - k)` of the omnitruncated cube, where `k` is the number of nonzero
coordinates of `r` and `n = #ι` (`TauCeti.quarticTruncationMap_mem_omnitruncatedCubeFace_iff`,
`TauCeti.image_quarticTruncationMap_quarticCellFace`). In dimension three these are the six
octagons, twelve quadrilaterals and eight hexagons of the truncated cuboctahedron.

## Main definitions

* `TauCeti.omnitruncatedCubeFace r`: the face of the omnitruncated cube at `r`.

## Main results

* `TauCeti.quarticTruncationMap_mem_omnitruncatedCubeFace_iff`: the truncation map respects the
  labels.
* `TauCeti.image_quarticTruncationMap_quarticCellFace`: the truncation map carries the face of the
  compactified cell at `r` onto the face of the omnitruncated cube at `r`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (compactified unstable manifolds, whose strata are products
  of trajectory spaces with an unstable manifold).
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. 18 (2012), 369–450, arXiv:1205.0713 (compactified half-trajectory
  spaces with their broken ends).
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The **face of the omnitruncated cube** at the sign vector `r`, for `k` the number of nonzero
coordinates of `r`: the points `a` of the omnitruncated cube on the supporting hyperplane
`∑ i, r i * a i = k (2 n - k)`, where `n = #ι`. -/
def omnitruncatedCubeFace (r : ι → SignType) : Set (ι → ℝ) :=
  {a ∈ omnitruncatedCube ι |
    ∑ i, (r i : ℝ) * a i = #(signSupport r) * (2 * Fintype.card ι - #(signSupport r))}

theorem mem_omnitruncatedCubeFace_iff {r : ι → SignType} {a : ι → ℝ} :
    a ∈ omnitruncatedCubeFace r ↔ a ∈ omnitruncatedCube ι ∧
      ∑ i, (r i : ℝ) * a i = #(signSupport r) * (2 * Fintype.card ι - #(signSupport r)) :=
  Iff.rfl

theorem omnitruncatedCubeFace_subset (r : ι → SignType) :
    omnitruncatedCubeFace r ⊆ omnitruncatedCube ι :=
  fun _ ha ↦ ha.1

private theorem sum_coe_mul_eq_sum_signSupport (r : ι → SignType) (a : ι → ℝ) :
    ∑ i, (r i : ℝ) * a i = ∑ i ∈ signSupport r, (r i : ℝ) * a i :=
  (sum_subset (subset_univ _) fun i _ hi ↦ by
    rw [mem_signSupport, not_not] at hi
    simp [hi]).symm

/-- The hyperplane of the face of `r` supports the omnitruncated cube. -/
theorem sum_coe_mul_le_of_mem_omnitruncatedCube {a : ι → ℝ} (ha : a ∈ omnitruncatedCube ι)
    (r : ι → SignType) :
    ∑ i, (r i : ℝ) * a i ≤ #(signSupport r) * (2 * Fintype.card ι - #(signSupport r)) := by
  rw [sum_coe_mul_eq_sum_signSupport]
  exact (sum_le_sum fun i _ ↦ SignType.coe_mul_le_abs _ _).trans
    (mem_omnitruncatedCube_iff.1 ha _)

/-- **The truncation map respects the labels of the faces**: a point of the compactified cell is
broken at `r` exactly when its image lies on the face of the omnitruncated cube at `r`. -/
theorem quarticTruncationMap_mem_omnitruncatedCubeFace_iff {x : (ι → ℝ) × (ι → ι → EReal)}
    (hx : x ∈ quarticCompactifiedCell ι) {r : ι → SignType} :
    quarticTruncationMap x ∈ omnitruncatedCubeFace r ↔ x ∈ quarticCellFace r := by
  have ha := quarticTruncationMap_mem_omnitruncatedCube hx
  rw [mem_omnitruncatedCubeFace_iff, mem_quarticCellFace_iff, and_iff_right ha, and_iff_right hx,
    sum_coe_mul_eq_sum_signSupport]
  have hle : ∀ i ∈ signSupport r, (r i : ℝ) * quarticTruncationMap x i ≤
      |quarticTruncationMap x i| := fun i _ ↦ SignType.coe_mul_le_abs _ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hS := (mem_omnitruncatedCube_iff.1 ha (signSupport r)).antisymm
      (h.symm.trans_le (sum_le_sum hle))
    have hface := (sum_abs_quarticTruncationMap_eq_iff hx).1 hS
    have heq := (sum_eq_sum_iff_of_le hle).1 (h.trans hS.symm)
    intro i hi
    have hi' : i ∈ signSupport r := mem_signSupport.2 hi
    refine ⟨?_, fun j hj ↦ (hface i hi').2 j (by simp [hj])⟩
    -- The sign of `y i` is that of the coordinate `i` of the image, which is `r i`.
    have hpos : 0 < |quarticTruncationMap x i| := by
      rw [quarticTruncationMap_apply, abs_mul, (hface i hi').1, one_mul]
      exact abs_pos.2 (card_add_sum_tanh_pos_of_mem_quarticCompactifiedCell hx i).ne'
    rw [← sign_mul_abs (x.1 i), (hface i hi').1, mul_one, ← sign_quarticTruncationMap hx]
    have h₁ := heq i hi'
    congr 1
    cases hr : r i
    · exact absurd hr hi
    · refine sign_neg ?_
      rw [hr] at h₁
      simp only [SignType.coe_neg_one, neg_one_mul] at h₁
      linarith
    · refine sign_pos ?_
      rw [hr] at h₁
      simp only [SignType.coe_one, one_mul] at h₁
      linarith
  · have hS : ∑ i ∈ signSupport r, |quarticTruncationMap x i| =
        #(signSupport r) * (2 * Fintype.card ι - #(signSupport r)) :=
      (sum_abs_quarticTruncationMap_eq_iff hx).2 fun i hi ↦ by
        rw [mem_signSupport] at hi
        exact ⟨by rw [(h i hi).1, SignType.abs_coe_of_ne_zero hi], fun j hj ↦
          (h i hi).2 j (by simpa using hj)⟩
    rw [← hS]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_signSupport] at hi
    rw [quarticTruncationMap_apply, (h i hi).1, abs_mul,
      abs_of_pos (card_add_sum_tanh_pos_of_mem_quarticCompactifiedCell hx i),
      SignType.abs_coe_of_ne_zero hi, ← mul_assoc]
    congr 1
    cases hr : r i <;> simp_all

/-- The truncation map carries the face of the compactified cell at `r` onto the face of the
omnitruncated cube at `r`. -/
theorem image_quarticTruncationMap_quarticCellFace (r : ι → SignType) :
    quarticTruncationMap '' quarticCellFace r = omnitruncatedCubeFace r := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx ↦
    (quarticTruncationMap_mem_omnitruncatedCubeFace_iff (quarticCellFace_subset r hx)).2 hx)
    fun a ha ↦ ?_
  obtain ⟨x, hx, rfl⟩ :=
    image_quarticTruncationMap_quarticCompactifiedCell.superset (omnitruncatedCubeFace_subset r ha)
  exact ⟨x, (quarticTruncationMap_mem_omnitruncatedCubeFace_iff hx).1 ha, rfl⟩

end TauCeti
