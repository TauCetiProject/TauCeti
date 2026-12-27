/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Opening.Tree
public import TauCeti.Examples.Combinatorics.CombinatorialMap.Opening.Basic
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Examples of openings of pointed quadrangulations

* The path of two edges with the labels `0`, `1`, `2` opens to a tree.
* The path of two edges with label `1` at its middle vertex and label `0` at its ends opens to a map
  with one vertex and one edge, which is not a tree. So one cannot drop the hypothesis that the
  labels have only one local minimum.
* A planar quadrangulation with two faces, eight darts and four vertices, pointed at a vertex `v`
  of degree two. It is the closure of the labelled tree in which the root has label `0` and two
  children with label `-1`, and it opens to this tree. In each face, the edge of the opening joins
  the vertex of maximal label to the vertex before it along the face.
-/

public section

namespace TauCeti.Examples.OpeningTree

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.ContourMap TauCeti.Examples.BipartiteMap
  TauCeti.Examples.OpeningMap TauCeti.Examples.SmallMaps

/-! ### The path of two edges -/

/-- The path of two edges with the labels `0`, `1`, `2` opens to a tree. -/
example : (cherry.cvsOpening cherryLabel isQuadrangulation_cherry cherryLabel_σ
    cherryLabel_α).IsTree := by
  refine (isTree_cvsOpening_iff _ _ _ (v := cherry.vertexOf 1) ?_).2 isPlanar_cherry
  refine cherry.vertexOf_surjective.forall.2 fun x hx ↦ ?_
  -- All the darts at the vertex of `x` are ascending, in particular `x` and `σ x`.
  have h₁ := hx.mem_openingDarts rfl
  have h₂ := hx.mem_openingDarts (cherry.vertexOf_σ x)
  rw [mem_openingDarts_iff, cherry_α] at h₁ h₂
  rw [cherry_σ] at h₂
  obtain rfl : x = 1 := by
    clear hx
    decide +revert
  rfl

/-- The labels `0`, `1`, `0` on the path of two edges: the middle vertex has label `1`, and the two
ends have label `0`. -/
def twoMinimaLabel : Fin 4 → ℤ := ![1, 0, 1, 0]

/-- The values of `twoMinimaLabel`. -/
theorem twoMinimaLabel_def : twoMinimaLabel = ![1, 0, 1, 0] := (rfl)

/-- The label `twoMinimaLabel` is constant under the rotation of `cherry`. -/
theorem twoMinimaLabel_σ (x : Fin 4) : twoMinimaLabel (cherry.σ x) = twoMinimaLabel x := by
  rw [cherry_σ]
  decide +revert

/-- The label `twoMinimaLabel` changes by `1` along the edges of `cherry`, in absolute value. -/
theorem twoMinimaLabel_α (x : Fin 4) :
    |twoMinimaLabel (cherry.α x) - twoMinimaLabel x| = 1 := by
  rw [cherry_α]
  decide +revert

/-- With the smallest label at both of its ends, the path of two edges does not open to a tree: the
opening has one edge, and both of its darts start at the middle vertex. -/
example : ¬ (cherry.cvsOpening twoMinimaLabel isQuadrangulation_cherry twoMinimaLabel_σ
    twoMinimaLabel_α).IsTree := by
  intro h
  have hE := h.vertexCount_eq
  rw [edgeCount_cvsOpening, isContourMap_cherry.faceCount_eq_one two_ne_zero,
    ← natCard_vertex] at hE
  have : Subsingleton (cherry.cvsOpening twoMinimaLabel isQuadrangulation_cherry twoMinimaLabel_σ
      twoMinimaLabel_α).Vertex := by
    refine ⟨(vertexOf_surjective _).forall₂.2 fun x y ↦ ?_⟩
    rw [vertexOf_cvsOpening_eq_iff]
    have key (z : {x // x ∈ openingDarts cherry twoMinimaLabel}) :
        cherry.vertexOf (cherry.α z) = cherry.vertexOf 0 := by
      obtain ⟨z, hz⟩ := z
      rw [mem_openingDarts_iff, cherry_α] at hz
      obtain rfl | rfl : z = 1 ∨ z = 3 := by
        clear * - hz
        decide +revert
      · simp [cherry_α, swap_apply_def]
      · simpa [cherry_α, swap_apply_def] using cherry.vertexOf_σ 0
    rw [key, key]
  have := Finite.card_le_one_iff_subsingleton.2 this
  omega

/-! ### A quadrangulation with two faces -/

/-- The closure of the tree in which the root `r` has label `0` and two children `a`, `c` with label
`-1`. The darts `0`, `4` start at `r`, the darts `1`, `2` at `a`, the darts `5`, `6` at `c`, and the
darts `3`, `7` at the additional vertex `v`. The corner `i` of the tree has the arc with the darts
`2 * i` and `2 * i + 1`, which goes to the next corner with a smaller label, or to `v`. -/
def closedCherry : CombinatorialMap (Fin 8) where
  σ := swap 0 4 * swap 1 2 * swap 5 6 * swap 3 7
  α := swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The rotation of `closedCherry`. -/
theorem closedCherry_σ : closedCherry.σ = swap 0 4 * swap 1 2 * swap 5 6 * swap 3 7 := (rfl)

/-- The edge involution of `closedCherry`. -/
theorem closedCherry_α : closedCherry.α = swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7 := (rfl)

/-- The map `closedCherry` is planar. -/
theorem isPlanar_closedCherry : closedCherry.IsPlanar := by
  rw [isPlanar_iff_ofTwo]
  decide +kernel

/-- The two faces of `closedCherry` have degree `4`. -/
theorem isQuadrangulation_closedCherry : closedCherry.IsQuadrangulation := by
  simp only [isQuadrangulation_iff, faceDegree_def, facePerm_def, closedCherry_σ, closedCherry_α,
    ← Perm.cycleLenOf_eq_minimalPeriod]
  decide +kernel

/-- The labels of the vertices of `closedCherry`: `2` at `r`, `1` at `a` and `c`, and `0` at `v`. -/
def closedCherryLabel : Fin 8 → ℤ := ![2, 1, 1, 0, 2, 1, 1, 0]

/-- The values of `closedCherryLabel`. -/
theorem closedCherryLabel_def : closedCherryLabel = ![2, 1, 1, 0, 2, 1, 1, 0] := (rfl)

/-- The label `closedCherryLabel` is constant under the rotation of `closedCherry`. -/
theorem closedCherryLabel_σ (x : Fin 8) :
    closedCherryLabel (closedCherry.σ x) = closedCherryLabel x := by
  rw [closedCherry_σ]
  decide +revert

/-- The label `closedCherryLabel` changes by `1` along the edges of `closedCherry`, in absolute
value. -/
theorem closedCherryLabel_α (x : Fin 8) :
    |closedCherryLabel (closedCherry.α x) - closedCherryLabel x| = 1 := by
  rw [closedCherry_α]
  decide +revert

/-- The opening of `closedCherry`. -/
noncomputable def openedClosedCherry :
    CombinatorialMap {x // x ∈ openingDarts closedCherry closedCherryLabel} :=
  closedCherry.cvsOpening closedCherryLabel isQuadrangulation_closedCherry closedCherryLabel_σ
    closedCherryLabel_α

/-- The map `openedClosedCherry` is the opening of `closedCherry`. -/
theorem openedClosedCherry_def : openedClosedCherry =
    closedCherry.cvsOpening closedCherryLabel isQuadrangulation_closedCherry closedCherryLabel_σ
      closedCherryLabel_α := (rfl)

/-- The only local minimum of the labels of `closedCherry` is `v`. -/
theorem eq_of_isLocalMinVertex_closedCherry (u : closedCherry.Vertex)
    (hu : closedCherry.IsLocalMinVertex closedCherryLabel u) : u = closedCherry.vertexOf 3 := by
  obtain ⟨x, rfl⟩ := closedCherry.vertexOf_surjective u
  -- All the darts at the vertex of `x` are ascending, in particular `x` and `σ x`.
  have h₁ := hu.mem_openingDarts rfl
  have h₂ := hu.mem_openingDarts (closedCherry.vertexOf_σ x)
  rw [mem_openingDarts_iff, closedCherry_α] at h₁ h₂
  rw [closedCherry_σ] at h₂
  obtain rfl | rfl : x = 3 ∨ x = 7 := by
    clear hu
    decide +revert
  · rfl
  · exact closedCherry.vertexOf_σ 3

/-- **The quadrangulation `closedCherry`, pointed at `v`, opens to a tree.** -/
theorem isTree_openedClosedCherry : openedClosedCherry.IsTree :=
  (isTree_cvsOpening_iff _ _ _ eq_of_isLocalMinVertex_closedCherry).2 isPlanar_closedCherry

/-- The labels of the opening are `2` at the darts `1` and `5`, which start at `r` in the opening,
and `1` at the darts `3` and `7`, which start at `a` and `c`. Minus the label `2` of the root dart
`1`, they are the labels `0` and `-1` of the tree. -/
example (x : {x // x ∈ openingDarts closedCherry closedCherryLabel}) :
    ((x : Fin 8) = 1 ∨ (x : Fin 8) = 5) ∧ cvsOpeningLabel closedCherry closedCherryLabel x = 2 ∨
      ((x : Fin 8) = 3 ∨ (x : Fin 8) = 7) ∧
        cvsOpeningLabel closedCherry closedCherryLabel x = 1 := by
  have h : ∀ y : Fin 8, y ∈ openingDarts closedCherry closedCherryLabel →
      (y = 1 ∨ y = 5) ∧ closedCherryLabel (closedCherry.α y) = 2 ∨
        (y = 3 ∨ y = 7) ∧ closedCherryLabel (closedCherry.α y) = 1 := by
    simp only [mem_openingDarts_iff, closedCherry_α]
    decide
  simpa only [cvsOpeningLabel_apply] using h x x.property

/-- In the face `0, 2, 7, 5` of `closedCherry`, which visits `r`, `a`, `v`, `c`, the opening draws
the edge from `c` to `r`, with the darts `7` and `5`. -/
example (x : {x // x ∈ openingDarts closedCherry closedCherryLabel}) (hx : (x : Fin 8) = 7) :
    (openedClosedCherry.α x : Fin 8) = 5 := by
  have h : closedCherry.facePerm 7 = 5 := by
    rw [facePerm_def, closedCherry_σ, closedCherry_α]
    decide
  refine (coe_cvsOpening_α_apply_of_facePerm_iterate_mem _ _ _ _ _ x one_pos (by decide) ?_).trans
    ?_ <;> rw [Function.iterate_one, hx, h]
  rw [mem_openingDarts_iff, closedCherry_α]
  decide

/-- In the face `1, 4, 6, 3` of `closedCherry`, which visits `a`, `r`, `c`, `v`, the opening draws
the edge from `a` to `r`, with the darts `3` and `1`. -/
example (x : {x // x ∈ openingDarts closedCherry closedCherryLabel}) (hx : (x : Fin 8) = 3) :
    (openedClosedCherry.α x : Fin 8) = 1 := by
  have h : closedCherry.facePerm 3 = 1 := by
    rw [facePerm_def, closedCherry_σ, closedCherry_α]
    decide
  refine (coe_cvsOpening_α_apply_of_facePerm_iterate_mem _ _ _ _ _ x one_pos (by decide) ?_).trans
    ?_ <;> rw [Function.iterate_one, hx, h]
  rw [mem_openingDarts_iff, closedCherry_α]
  decide

end TauCeti.Examples.OpeningTree
