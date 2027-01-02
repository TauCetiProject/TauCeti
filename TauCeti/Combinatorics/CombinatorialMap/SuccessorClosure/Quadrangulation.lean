/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Vertex
public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Combinatorics.CombinatorialMap.LabelledTree

/-!
# The closure of a labelled map is a quadrangulation

Let `T` be a combinatorial map on finitely many darts, with integer labels that are constant around
the vertices and change by at most `1` along the edges. The closed map
`TauCeti.CombinatorialMap.closureMap` of `T`, with all corners active, joins every corner to its
successor, or to an extra vertex in its face when it has none. This file proves that the closed map
is a quadrangulation, with one face for each edge of `T`, and that it has the Euler characteristic
of `T`. So if `T` is a labelled tree, then the closed map is a planar quadrangulation: this is the
construction of Cori–Vauquelin–Schaeffer.

Consider an edge of `T` and one of its darts `d` such that the label does not go down along `d`, and
let `φ` be the face permutation of `T`. The four darts of the face of the closed map that contains
this edge are, in the order of the face permutation of the closed map,

* `(d, false)`, `(α d, false)`, `(φ d, true)`, `(j, true)` if the label goes up by `1` along `d`,
  where `j` is the successor of `φ d`;
* `(d, false)`, `(σ d, true)`, `(α d, false)`, `(φ d, true)` if the two ends of the edge have the
  same label.

## Main definitions

* `TauCeti.CombinatorialMap.closureFaceEquiv`: the faces of the closed map are the edges of `T`.

## Main statements

* `TauCeti.CombinatorialMap.isQuadrangulation_closureMap`: the closed map is a quadrangulation.
* `TauCeti.CombinatorialMap.faceCount_closureMap`, `TauCeti.CombinatorialMap.eulerChar_closureMap`:
  its number of faces and its Euler characteristic.
* `TauCeti.CombinatorialMap.isPlanar_closureMap_iff`: it is planar iff `T` is.
* `TauCeti.CombinatorialMap.closureMap_tree_isPlanar_isQuadrangulation`: the closed map of a
  labelled tree is a planar quadrangulation.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, Lemmas 5.3 and 5.4; pp. 31–33 of arXiv:1101.4856v2.
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {T : CombinatorialMap D} {ℓ : D → ℤ} {A : Set D}

/-! ### The faces of the closed map -/

section Faces

variable [Finite D] (h : Bijective (T.closureRotation ℓ univ))
  (hσ : ∀ d, ℓ (T.σ d) = ℓ d) (hα : ∀ d, |ℓ (T.α d) - ℓ d| ≤ 1)
include hσ hα

omit [Finite D] hα in
/-- Suppose that all corners are active and that the labels are constant around the vertices. If the
label goes up by `1` along the dart `d`, then the boundary of a face of the closed map leads from
`(d, false)` to `(α d, false)`. -/
theorem facePerm_closureMap_false_of_label_eq_add_one {d : D} (hd : ℓ (T.α d) = ℓ d + 1) :
    (T.closureMap ℓ univ h).facePerm (⟨d, mem_univ d⟩, false) = (⟨T.α d, mem_univ _⟩, false) := by
  have hφ : T.facePerm (T.α d) = T.σ d := by simp
  have hψ : T.facePerm.symm (T.σ d) = T.α d := T.facePerm.symm_apply_eq.2 hφ.symm
  have hs : T.closureSucc ℓ univ (T.α d) = some (T.σ d) := by
    rw [← hφ]
    exact closureSucc_eq_some_facePerm (mem_univ _) (by rw [hφ, hσ]; omega)
  have hret : inducedMap T.facePerm.symm (T.closureCornerSet ℓ univ (T.σ d)) (T.σ d) = T.α d :=
    (inducedMap_of_apply_mem
      (hψ ▸ T.mem_closureCornerSet_of_closureSucc ℓ univ (mem_univ _) hs)).trans hψ
  have hne : T.α d ≠ T.σ d := fun h ↦ closureSucc_ne_some_self (hs.trans (by rw [h]))
  rw [facePerm_closureMap_apply, Bool.not_false,
    closureRotation_true_of_mem T ℓ univ (mem_univ _),
    closureTarget_of_ne T ℓ univ _ _ (hret.trans_ne hne)]
  exact Prod.ext (Subtype.ext hret) rfl

omit [Finite D] in
/-- Suppose that all corners are active and that the labels are constant around the vertices and
change by at most `1` along the edges. If the label does not go up along the dart `d`, then the
boundary of a face of the closed map leads from `(d, false)` to `(σ d, true)`. -/
theorem facePerm_closureMap_false_of_label_le {d : D} (hd : ℓ (T.α d) ≤ ℓ d) :
    (T.closureMap ℓ univ h).facePerm (⟨d, mem_univ d⟩, false) = (⟨T.σ d, mem_univ _⟩, true) := by
  have hφ : T.facePerm.symm (T.σ d) = T.α d := by simp [symm_apply_eq]
  rw [facePerm_closureMap_apply, Bool.not_false,
    closureRotation_true_of_mem T ℓ univ (mem_univ _)]
  exact (isUnitDrop_univ_of_abs_sub_le_one hσ hα).closureTarget_of_label_le (mem_univ _)
    (absurd rfl) (mem_univ _) (by rw [hφ, hσ]; exact hd)

omit [Finite D] hα in
/-- Suppose that all corners are active and that the labels are constant around the vertices. If the
two ends of the edge of `d` have the same label, then the boundary of a face of the closed map leads
from `(φ d, true)` to `(d, false)`. -/
theorem facePerm_closureMap_true_of_label_eq {d : D} (hd : ℓ (T.α d) = ℓ d) :
    (T.closureMap ℓ univ h).facePerm (⟨T.facePerm d, mem_univ _⟩, true) =
      (⟨d, mem_univ d⟩, false) := by
  have hℓ : ℓ (T.facePerm d) = ℓ d := (T.label_facePerm ℓ hσ d).trans hd
  rw [facePerm_closureMap_apply, Bool.not_true]
  exact closureRotation_false_of_iterate_facePerm_eq one_pos rfl hℓ (by omega)

/-- Suppose that all corners are active and that the labels are constant around the vertices and
change by at most `1` along the edges. If the label goes up by `1` along the dart `d`, then the
corner `φ d` has a successor `j`, and the boundary of a face of the closed map leads from
`(φ d, true)` to `(j, true)` and then to `(d, false)`. -/
theorem exists_facePerm_closureMap_true_of_label_eq_add_one {d : D} (hd : ℓ (T.α d) = ℓ d + 1) :
    ∃ j, T.closureSucc ℓ univ (T.facePerm d) = some j ∧
      (T.closureMap ℓ univ h).facePerm (⟨T.facePerm d, mem_univ _⟩, true) =
        (⟨j, mem_univ j⟩, true) ∧
      (T.closureMap ℓ univ h).facePerm (⟨j, mem_univ j⟩, true) = (⟨d, mem_univ d⟩, false) := by
  have hT := isUnitDrop_univ_of_abs_sub_le_one hσ hα
  have hℓ : ℓ (T.facePerm d) = ℓ d + 1 := (T.label_facePerm ℓ hσ d).trans hd
  -- The face comes back to `d`, which has the label `ℓ (φ d) - 1`.
  obtain ⟨j, hj⟩ : ∃ j, T.closureSucc ℓ univ (T.facePerm d) = some j :=
    Option.ne_none_iff_exists'.1 fun hnone ↦
      (closureSucc_eq_none_iff_forall_faceOf (T.facePerm.injective.mem_periodicPts _)).1 hnone d
        (mem_univ _) (T.faceOf_facePerm d).symm (by omega)
  refine ⟨j, hj, ?_, ?_⟩
  · rw [facePerm_closureMap_apply, Bool.not_true,
      closureRotation_false_of_closureSucc_eq_some T ℓ univ hj]
    refine hT.closureTarget_of_label_le (mem_univ _)
      (fun _ ↦ T.facePerm.injective.mem_periodicPts _) (mem_univ _) ?_
    rw [symm_apply_apply, label_eq_of_closureSucc_eq_some hj]
    omega
  · have hℓj := label_eq_of_closureSucc_eq_some hj
    -- By the unit-drop condition, `j` is the first corner after `φ d` with a smaller label.
    obtain ⟨n, -, hnj, -, hfirst⟩ :=
      nextVisit_eq_some_iff.1 ((hT.closureSucc_eq_nextVisit_lt (mem_univ _)).symm.trans hj)
    rw [← iterate_succ_apply] at hnj
    -- Strictly between `d` and `j`, the labels are greater than `ℓ d`.
    have hlt (k : ℕ) (hk : 0 < k) (hkn : k < n + 1) : ℓ j < ℓ (T.facePerm^[k] d) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
      rw [iterate_succ_apply]
      obtain rfl | hk0 := k.eq_zero_or_pos
      · rw [iterate_zero_apply]
        omega
      · by_contra! hle
        exact hfirst k hk0 (by omega) ⟨mem_univ _, by omega⟩
    rw [facePerm_closureMap_apply, Bool.not_true]
    have hjd : ℓ j = ℓ d := by omega
    exact hT.closureRotation_false_of_iterate_facePerm_eq n.succ_pos hnj hjd
      fun k hk hkn _ ↦ hlt k hk hkn

omit [Finite D] in
/-- **The two corners of an edge of `T` give one face.** If all corners are active and the labels
are constant around the vertices and change by at most `1` along the edges, then the arriving ends
of the corners `d` and `α d` lie in the same face of the closed map. -/
theorem faceOf_closureMap_false_α (d : D) :
    (T.closureMap ℓ univ h).faceOf (⟨T.α d, mem_univ _⟩, false) =
      (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false) := by
  have hup {d : D} (hd : ℓ (T.α d) = ℓ d + 1) :
      (T.closureMap ℓ univ h).faceOf (⟨T.α d, mem_univ _⟩, false) =
        (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false) := by
    rw [← facePerm_closureMap_false_of_label_eq_add_one h hσ hd, faceOf_facePerm]
  obtain hd | hd | hd : ℓ (T.α d) = ℓ d ∨ ℓ (T.α d) = ℓ d + 1 ∨ ℓ d = ℓ (T.α d) + 1 := by
    have := abs_le.1 (hα d)
    omega
  · rw [← facePerm_closureMap_true_of_label_eq h hσ hd, faceOf_facePerm, facePerm_apply,
      ← facePerm_closureMap_false_of_label_le h hσ hα (d := T.α d) (by simp [hd]), faceOf_facePerm]
  · exact hup hd
  · simpa using (hup (d := T.α d) (by simpa using hd)).symm

/-- **The closure of a labelled map is a quadrangulation.** If the labels are constant around the
vertices of `T` and change by at most `1` along its edges, then every face of the closed map with
all corners active has degree `4`. -/
theorem isQuadrangulation_closureMap : (T.closureMap ℓ univ h).IsQuadrangulation := by
  set Q := T.closureMap ℓ univ h
  -- It is enough to go around the face from the arriving end of a corner `d` where the label does
  -- not go down.
  have key (d : D) (hd : ℓ d ≤ ℓ (T.α d)) : Q.faceDegree (⟨d, mem_univ d⟩, false) = 4 := by
    have hback := facePerm_closureMap_false_of_label_le h hσ hα (d := T.α d) (by simpa using hd)
    rw [← facePerm_apply] at hback
    obtain hd | hd : ℓ (T.α d) = ℓ d ∨ ℓ (T.α d) = ℓ d + 1 := by
      have := abs_le.1 (hα d)
      omega
    · have htwo (d : D) (hd : ℓ (T.α d) = ℓ d) :
          Q.facePerm^[2] (⟨d, mem_univ d⟩, false) = (⟨T.α d, mem_univ _⟩, false) := by
        have h₁ := facePerm_closureMap_false_of_label_le h hσ hα hd.le
        have h₂ := facePerm_closureMap_true_of_label_eq h hσ (d := T.α d) (by simp [hd])
        simp only [facePerm_apply T, α_α] at h₂
        rw [iterate_succ_apply', iterate_one, h₁, h₂]
      exact faceDegree_eq_four (htwo d hd) ((htwo _ (by simp [hd])).trans (by simp))
        (by simp [T.α_free])
    · obtain ⟨j, -, h₃, h₄⟩ := exists_facePerm_closureMap_true_of_label_eq_add_one h hσ hα hd
      refine faceDegree_eq_four (y := (⟨T.facePerm d, mem_univ _⟩, true)) ?_ ?_ (by simp)
      · rw [iterate_succ_apply', iterate_one,
          facePerm_closureMap_false_of_label_eq_add_one h hσ hd, hback]
      · rw [iterate_succ_apply', iterate_one, h₃, h₄]
  refine isQuadrangulation_iff.2 fun x ↦ ?_
  obtain ⟨⟨d, _⟩, hd⟩ := exists_faceOf_closureMap_false_eq h (Q.faceOf x)
  rw [← faceDegree_eq_of_faceOf_eq _ hd]
  obtain hd | hd := le_total (ℓ d) (ℓ (T.α d))
  · exact key d hd
  · rw [← faceDegree_eq_of_faceOf_eq _ (faceOf_closureMap_false_α h hσ hα d)]
    exact key _ (by simpa using hd)

/-- If the labels are constant around the vertices of `T` and change by at most `1` along its edges,
then the closed map with all corners active has as many faces as `T` has edges. -/
theorem faceCount_closureMap : (T.closureMap ℓ univ h).faceCount = T.edgeCount := by
  have h₁ := (isQuadrangulation_closureMap h hσ hα).edgeCount_eq
  have h₂ := T.two_mul_edgeCount
  rw [edgeCount_closureMap, Nat.card_coe_set_eq, ncard_univ] at h₁
  omega

/-- **The edges of `T` are the faces of the closed map**, when all corners are active and the labels
are constant around the vertices of `T` and change by at most `1` along its edges: the edge of a
dart `d` of `T` corresponds to the face of the arriving end `(d, false)`. -/
noncomputable def closureFaceEquiv : T.Edge ≃ (T.closureMap ℓ univ h).Face :=
  .ofBijective
    (Quotient.lift (fun d ↦ (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false))
      fun _ _ hd ↦ Perm.SameCycle.apply_eq_of_apply_eq
        (f := fun d ↦ (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false)) hd
        (faceOf_closureMap_false_α h hσ hα)) <| by
    refine Surjective.bijective_of_nat_card_le (fun f ↦ ?_) ?_
    · obtain ⟨⟨d, _⟩, hd⟩ := exists_faceOf_closureMap_false_eq h f
      exact ⟨Quotient.mk _ d, hd⟩
    · rw [natCard_edge, natCard_face, faceCount_closureMap h hσ hα]

/-- Under `closureFaceEquiv`, the edge of the dart `d` of `T` corresponds to the face of
`(d, false)`. -/
@[simp]
theorem closureFaceEquiv_edgeOf (d : D) :
    closureFaceEquiv h hσ hα (T.edgeOf d) =
      (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false) := by
  rw [edgeOf_def, closureFaceEquiv, ofBijective_apply, Quotient.lift_mk]

/-- Under `closureFaceEquiv`, the face of `(d, false)` corresponds to the edge of the dart `d` of
`T`. -/
@[simp]
theorem closureFaceEquiv_symm_faceOf_false (d : D) :
    (closureFaceEquiv h hσ hα).symm ((T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false)) =
      T.edgeOf d := by
  rw [symm_apply_eq, closureFaceEquiv_edgeOf]

/-- If all corners are active and the labels are constant around the vertices and change by at most
`1` along the edges, then the arriving ends of two corners `d` and `d'` lie in the same face of the
closed map iff `d` and `d'` belong to the same edge of `T`. -/
theorem faceOf_closureMap_false_eq_iff {d d' : D} :
    (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false) =
        (T.closureMap ℓ univ h).faceOf (⟨d', mem_univ d'⟩, false) ↔
      T.edgeOf d = T.edgeOf d' := by
  rw [← closureFaceEquiv_edgeOf h hσ hα, ← closureFaceEquiv_edgeOf h hσ hα,
    EmbeddingLike.apply_eq_iff_eq]

/-! ### Euler characteristic and planarity -/

/-- If the labels are constant around the vertices of `T` and change by at most `1` along its edges,
then the closed map with all corners active has the Euler characteristic of `T`. -/
theorem eulerChar_closureMap : (T.closureMap ℓ univ h).eulerChar = T.eulerChar := by
  have hE := T.two_mul_edgeCount
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount,
    eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, vertexCount_closureMap_univ,
    edgeCount_closureMap, faceCount_closureMap h hσ hα, Nat.card_coe_set_eq, ncard_univ, ← hE]
  push_cast
  ring

/-- If the labels are constant around the vertices of `T` and change by at most `1` along its edges,
then the closed map with all corners active has the genus of `T`. -/
theorem genus_closureMap : (T.closureMap ℓ univ h).genus = T.genus := by
  rw [genus_eq_toNat, eulerChar_closureMap h hσ hα, genus_eq_toNat]

/-- **The closed map is planar iff `T` is**, when all corners are active and the labels are constant
around the vertices of `T` and change by at most `1` along its edges. -/
theorem isPlanar_closureMap_iff : (T.closureMap ℓ univ h).IsPlanar ↔ T.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, isConnected_closureMap_iff h, eulerChar_closureMap h hσ hα]

end Faces

/-! ### The quadrangulation of a labelled tree -/

section Tree

variable [Finite D] {r : D}

/-- **The Cori–Vauquelin–Schaeffer construction yields a planar quadrangulation.** The closure of a
labelled tree map, with all corners active, is planar and all its faces have degree `4`. -/
theorem closureMap_tree_isPlanar_isQuadrangulation (hT : T.IsLabelledTreeMap ℓ r) :
    (T.closureMap ℓ univ (T.bijective_closureRotation_tree ℓ)).IsPlanar ∧
      (T.closureMap ℓ univ (T.bijective_closureRotation_tree ℓ)).IsQuadrangulation :=
  ⟨(isPlanar_closureMap_iff _ hT.apply_σ hT.abs_apply_α_sub_le_one).2 hT.isTree.isPlanar,
    isQuadrangulation_closureMap _ hT.apply_σ hT.abs_apply_α_sub_le_one⟩

end Tree

end CombinatorialMap

end TauCeti
