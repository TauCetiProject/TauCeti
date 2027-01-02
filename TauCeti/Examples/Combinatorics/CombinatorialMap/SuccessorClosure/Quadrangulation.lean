/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Quadrangulation
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SuccessorClosure.Closure

/-!
# Examples of quadrangulations obtained by closing labelled maps

* The tree with one edge, root label `0` and child label `1`: its closure is the path of two edges
  from the extra vertex to the root and to the child, whose only face has degree `4`.
* The cherry, a root of label `0` with two children of label `1`: its closure has two faces of
  degree `4`, and the two leaves lie in different ones.
* The cherry with labels `0` at the root and `-1` at the two children: the four darts of the face
  that contains the edge of the first child, in order.
* The map on the torus with one vertex and one face, with all labels `0`: its closure is a
  quadrangulation of the torus. So the closure of a labelled map can be a quadrangulation of
  positive genus.
-/

public section

open Equiv Function Set

namespace TauCeti.Examples.SuccessorClosure

open CombinatorialMap ContourMap SmallMaps

/-! ### One edge -/

/-- The closure of the labelled tree with one edge has three vertices, two edges and one face. -/
example : let Q := singleEdge.closureMap edgeLabel univ (bijective_closureRotation_tree _ _)
    Q.IsPlanar ∧ Q.IsQuadrangulation ∧
      (Q.vertexCount, Q.edgeCount, Q.faceCount) = (3, 2, 1) := by
  have hσ : ∀ d, edgeLabel (singleEdge.σ d) = edgeLabel d := by
    rw [edgeLabel_def]; decide
  have hα : ∀ d, |edgeLabel (singleEdge.α d) - edgeLabel d| ≤ 1 := by
    rw [edgeLabel_def]; decide
  have h := bijective_closureRotation_tree singleEdge edgeLabel
  have hQ := (isPlanar_closureMap_iff h hσ hα).2 isPlanar_singleEdge
  have hE : singleEdge.edgeCount = 1 := edgeCount_fin (n := 1) _
  have hF := (faceCount_closureMap h hσ hα).trans hE
  have hquad := isQuadrangulation_closureMap h hσ hα
  exact ⟨hQ, hquad, by rw [hQ.vertexCount_eq_of_isQuadrangulation hquad, hquad.edgeCount_eq, hF]⟩

/-! ### The cherry -/

/-- The cherry with the labels `0, 1, 0, 1` is a labelled tree map, so its closure is a planar
quadrangulation. -/
example : cherryClosure.IsPlanar ∧ cherryClosure.IsQuadrangulation :=
  cherryClosure_def ▸ closureMap_tree_isPlanar_isQuadrangulation (r := 0)
    ⟨isContourMap_cherry.isTree two_ne_zero, cherryLabel_σ, abs_cherryLabel_α_sub_le_one, by
      rw [cherryLabel_def]; decide⟩

/-- The closure of the cherry has two faces, and each of them contains one of the two leaves. -/
example : cherryClosure.faceCount = 2 ∧
    cherryClosure.faceOf (⟨1, mem_univ _⟩, false) ≠
      cherryClosure.faceOf (⟨3, mem_univ _⟩, false) := by
  rw [cherryClosure_def]
  refine ⟨?_, ?_⟩
  · rw [faceCount_closureMap _ cherryLabel_σ abs_cherryLabel_α_sub_le_one, edgeCount_fin]
  · rw [Ne, faceOf_closureMap_false_eq_iff _ cherryLabel_σ abs_cherryLabel_α_sub_le_one,
      edgeOf_eq_edgeOf_iff, cherry_α]
    decide

/-! ### The face of an edge -/

/-- The labels `0` at the root and `-1` at the leaves of the cherry are constant around the
vertices. -/
theorem cherry_neg_label_σ (d : Fin (2 * 2)) :
    (![0, -1, 0, -1] : Fin (2 * 2) → ℤ) (cherry.σ d) = ![0, -1, 0, -1] d := by
  rw [cherry_σ]
  revert d
  decide

/-- The labels `0` at the root and `-1` at the leaves of the cherry change by at most `1` along the
edges. -/
theorem abs_cherry_neg_label_α_sub_le_one (d : Fin (2 * 2)) :
    |(![0, -1, 0, -1] : Fin (2 * 2) → ℤ) (cherry.α d) - ![0, -1, 0, -1] d| ≤ 1 := by
  rw [cherry_α]
  revert d
  decide

/-- The cherry with labels `0` at the root and `-1` at the two leaves. The leaf of the dart `1` is a
corner where the label goes up along the edge, so the face of the closed map that contains this edge
has the darts `(1, false)`, `(0, false)`, `(2, true)` and `(3, true)`, in this order. -/
example (h : Bijective (cherry.closureRotation ![0, -1, 0, -1] univ)) :
    let φ := (cherry.closureMap ![0, -1, 0, -1] univ h).facePerm
    φ (⟨1, mem_univ _⟩, false) = (⟨0, mem_univ _⟩, false) ∧
      φ (⟨0, mem_univ _⟩, false) = (⟨2, mem_univ _⟩, true) ∧
      φ (⟨2, mem_univ _⟩, true) = (⟨3, mem_univ _⟩, true) ∧
      φ (⟨3, mem_univ _⟩, true) = (⟨1, mem_univ _⟩, false) := by
  have hσ := cherry_neg_label_σ
  have hα := abs_cherry_neg_label_α_sub_le_one
  have hα1 : cherry.α 1 = 0 := by rw [cherry_α]; decide
  have hσ0 : cherry.σ 0 = 2 := by rw [cherry_σ]; decide
  have hφ1 : cherry.facePerm 1 = 2 := by rw [facePerm_apply, hα1, hσ0]
  have hφ2 : cherry.facePerm 2 = 3 := by rw [isContourMap_cherry.facePerm_eq]; decide
  have hup : (![0, -1, 0, -1] : Fin (2 * 2) → ℤ) (cherry.α 1) = ![0, -1, 0, -1] 1 + 1 := by
    rw [hα1]; decide
  have h₁ := facePerm_closureMap_false_of_label_eq_add_one h hσ hup
  have h₂ := facePerm_closureMap_false_of_label_le h hσ hα (d := 0) (by
    rw [cherry_α]; decide)
  obtain ⟨j, hj, h₃, h₄⟩ := exists_facePerm_closureMap_true_of_label_eq_add_one h hσ hα hup
  -- The successor of the root corner `2` is the next corner.
  have hs : cherry.closureSucc ![0, -1, 0, -1] univ 2 = some 3 := by
    rw [← hφ2]
    exact closureSucc_eq_some_facePerm (mem_univ _) (by rw [hφ2]; decide)
  obtain rfl : j = 3 := Option.some.inj (hj.symm.trans (by rw [hφ1, hs]))
  simp only [hα1, hσ0, hφ1] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃, h₄⟩

/-! ### Genus one -/

/-- The closure of the one-vertex map on the torus with all labels `0` is a quadrangulation of the
torus. -/
example : let Q := torus.closureMap (fun _ ↦ 0) univ (bijective_closureRotation_tree _ _)
    Q.IsConnected ∧ Q.IsQuadrangulation ∧ Q.genus = 1 := by
  have hα (d) : |(fun _ ↦ 0 : Fin 4 → ℤ) (torus.α d) - (fun _ ↦ 0 : Fin 4 → ℤ) d| ≤ 1 := by simp
  have h := bijective_closureRotation_tree torus fun _ ↦ 0
  exact ⟨(isConnected_closureMap_iff h).2 isConnected_torus,
    isQuadrangulation_closureMap h (fun _ ↦ rfl) hα,
    (genus_closureMap h (fun _ ↦ rfl) hα).trans genus_torus⟩

end TauCeti.Examples.SuccessorClosure
