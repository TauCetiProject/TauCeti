/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Mobile
public import TauCeti.Examples.Combinatorics.CombinatorialMap.Mobile

/-!
# Examples of bipartite maps obtained by closing labelled mobiles

* The mobile `node [leaf, node [leaf]]` with all labels `0`. Its two black vertices have degrees `1`
  and `2`, and its closure is a planar map with three vertices, three edges and two faces, of
  degrees `2` and `4`. The face of `(0, false)`, for the root `0`, has degree `2`: it is the face of
  the first black child. The face of `(0, true)`, the same edge in the other direction, has
  degree `4`.
* A black vertex of degree `3` whose white neighbours have the labels `0`, `2`, `1`. The closure has
  four vertices and three edges, and its only face has degree `6`.
-/

public section

open Equiv Function Set

namespace TauCeti.Examples.Mobile

open PlaneTree CombinatorialMap

/-! ### Two black vertices, of degrees `1` and `2` -/

section MobileMap

variable (h : Bijective (mobileMap.closureRotation (fun _ ↦ 0) {d | white mobileTree d = true}))

-- The closure is planar and bipartite, with three vertices, three edges and two faces.
example : let M := mobileMap.closureMap (fun _ ↦ 0) _ h
    M.IsPlanar ∧ M.IsBipartite ∧ (M.vertexCount, M.edgeCount, M.faceCount) = (3, 3, 2) := by
  have hT := isMobileMap_mobileMap
  have hP := hT.isPlanar_closureMap h
  have hE := (hT.edgeCount_closureMap h).trans (edgeCount_fin (n := 3) _)
  have hF := hT.faceCount_closureMap h
  -- The black vertices are those of the darts `1` and `3`.
  have hb : {d | white mobileTree d = false} = {1, 3, 5} := by
    ext d
    rw [mem_ofPred_eq, white_mobileTree]
    fin_cases d <;> simp
  have h₃₅ : mobileMap.vertexOf 5 = mobileMap.vertexOf 3 := by
    rw [vertexOf_eq_vertexOf_iff, mobileMap_σ]
    decide
  have h₁₃ : mobileMap.vertexOf 1 ≠ mobileMap.vertexOf 3 := by
    rw [ne_eq, vertexOf_eq_vertexOf_iff, mobileMap_σ]
    decide
  rw [hb, image_insert_eq, image_pair, h₃₅, pair_eq_singleton, ncard_pair h₁₃] at hF
  have hV := hP.vertexCount_sub_edgeCount_add_faceCount
  refine ⟨hP, hT.isBipartite_closureMap h, Prod.ext ?_ (Prod.ext hE hF)⟩
  simp only
  omega

-- The face of `(0, false)` is that of the first black child of the root, a leaf: it has degree `2`.
example : (mobileMap.closureMap (fun _ ↦ 0) _ h).faceDegree
    (⟨0, isMobileMap_mobileMap.color_root⟩, false) = 2 := by
  rw [isMobileMap_mobileMap.faceDegree_closureMap_root_of_isContourMap h
    isContourMap_mobileTree rfl]
  simp [mobileTree_def]

-- The face of `(0, true)` has degree `4`: it is the face of the second black child. Its next dart
-- is `(4, false)`, since the corners `0` and `4` have no successor.
example : (mobileMap.closureMap (fun _ ↦ 0) _ h).faceDegree
    (⟨0, isMobileMap_mobileMap.color_root⟩, true) = 4 := by
  have h₄ : white mobileTree 4 = true := by rw [white_mobileTree]; decide
  have hφ : mobileMap.facePerm = finRotate (2 * 3) := isContourMap_mobileTree.facePerm_eq
  have hstep : (mobileMap.closureMap (fun _ ↦ 0) _ h).facePerm
      (⟨0, isMobileMap_mobileMap.color_root⟩, true) = (⟨4, h₄⟩, false) := by
    rw [facePerm_closureMap_apply]
    refine isMobileMap_mobileMap.isUnitDrop.closureRotation_false_of_iterate_facePerm_eq
      (n := 2) two_pos (by rw [hφ]; simp only; decide) rfl fun k hk hk2 hkA ↦ ?_
    obtain rfl : k = 1 := by omega
    rw [hφ, mem_ofPred_eq, white_mobileTree] at hkA
    exact absurd hkA (by simp only; decide)
  have h₃ : mobileMap.α 4 = 3 := by rw [mobileMap_α]; decide
  have hdeg : mobileMap.vertexDegree 3 = 2 := by
    rw [vertexDegree_def, mobileMap_σ]
    exact minimalPeriod_eq_prime (p := 2) (by rw [IsPeriodicPt, IsFixedPt]; decide)
      (by rw [IsFixedPt]; decide)
  rw [← faceDegree_facePerm, hstep, isMobileMap_mobileMap.faceDegree_closureMap_false h, h₃, hdeg]

end MobileMap

/-! ### A black vertex of degree `3` -/

-- The closure is planar and bipartite, with four vertices, three edges and one face, of degree `6`.
example :
    let M := threeValentMap.closureMap ![0, 0, 2, 0, 1, 0] _
      isMobileMap_threeValentMap_021.bijective_closureRotation
    M.IsPlanar ∧ M.IsBipartite ∧ (M.vertexCount, M.edgeCount, M.faceCount) = (4, 3, 1) ∧
      M.faceDegree (⟨0, isMobileMap_threeValentMap_021.color_root⟩, false) = 6 := by
  have hT := isMobileMap_threeValentMap_021
  have h := hT.bijective_closureRotation
  have hP := hT.isPlanar_closureMap h
  have hE := (hT.edgeCount_closureMap h).trans (edgeCount_fin (n := 3) _)
  have hF := hT.faceCount_closureMap h
  have hb : threeValentMap.vertexOf '' {d | white threeValentTree d = false} =
      {threeValentMap.vertexOf 1} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨1, by rw [mem_ofPred_eq, white_threeValentTree]; decide,
      rfl⟩, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    rw [mem_ofPred_eq, white_threeValentTree] at hd
    rw [vertexOf_eq_vertexOf_iff, threeValentMap_σ]
    revert d
    decide
  rw [hb, ncard_singleton] at hF
  have hV := hP.vertexCount_sub_edgeCount_add_faceCount
  refine ⟨hP, hT.isBipartite_closureMap h, Prod.ext ?_ (Prod.ext hE hF), ?_⟩
  · simp only
    omega
  · rw [hT.faceDegree_closureMap_root_of_isContourMap h isContourMap_threeValentTree rfl]
    simp [threeValentTree_def]

end TauCeti.Examples.Mobile
