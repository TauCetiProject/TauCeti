/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Link

/-!
# Consumers of exact order-complex and barycentric links

These examples retain the original vertices and finite faces. They cover endpoints,
a middle vertex, a diamond, isolated and infinitely many unused vertices, and the
vertex, edge and top face of a triangle. The last example explains the obstruction
for a preorder with two distinct equivalent elements.
Proof development aided by Muse Spark and Codex.
-/

open Finset TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex

namespace TauCeti.Examples.BarycentricLinks

-- Both endpoints retain the other vertex as an actual link face.
example : {(1 : Fin 2)} ∈ link (orderComplex (Fin 2)).toPreAbstractSimplicialComplex {0} := by
  apply mem_link_nonempty.mpr
  refine ⟨by simp, by simp, ?_⟩
  change ({1} ∪ {0} : Finset (Fin 2)) ∈ orderComplex (Fin 2)
  simpa using (pair_mem_orderComplex_iff (1 : Fin 2) 0).mpr (by decide)

example : {(0 : Fin 2)} ∈ link (orderComplex (Fin 2)).toPreAbstractSimplicialComplex {1} := by
  apply mem_link_nonempty.mpr
  refine ⟨by simp, by simp, ?_⟩
  change ({0} ∪ {1} : Finset (Fin 2)) ∈ orderComplex (Fin 2)
  simpa using (pair_mem_orderComplex_iff (0 : Fin 2) 1).mpr (by decide)

-- The three-chain middle has the edge joining its lower and upper endpoints.
example : {(0 : Fin 3), 2} ∈
    link (orderComplex (Fin 3)).toPreAbstractSimplicialComplex {1} := by
  apply mem_link_nonempty.mpr
  refine ⟨by simp, by simp, ?_⟩
  change ({0, 2} ∪ {1} : Finset (Fin 3)) ∈ orderComplex (Fin 3)
  exact mem_orderComplex_iff'.mpr ⟨by simp, fun a _ b _ => le_total a b⟩

-- A product of two two-chains is a diamond, with a genuinely nontotal ambient order.
example : {((0, 0) : Fin 2 × Fin 2), (1, 1)} ∈
    link (orderComplex (Fin 2 × Fin 2)).toPreAbstractSimplicialComplex {(0, 1)} := by
  apply mem_link_nonempty.mpr
  refine ⟨by simp, by simp, ?_⟩
  change ({(0, 0), (1, 1)} ∪ {(0, 1)} : Finset (Fin 2 × Fin 2)) ∈
    orderComplex (Fin 2 × Fin 2)
  apply mem_orderComplex_iff'.mpr
  refine ⟨by simp, ?_⟩
  simp only [mem_union, mem_insert, mem_singleton]
  decide

example : ¬ ((0, 1) : Fin 2 × Fin 2) ≤ (1, 0) ∧
    ¬ ((1, 0) : Fin 2 × Fin 2) ≤ (0, 1) := by decide

-- Equality order is an antichain, even with an infinite ambient vertex type.
section Antichain

/-- An infinite vertex type, equipped locally with equality order in the antichain example. -/
public structure Isolated where
  /-- The original natural-number label of this unused ambient vertex. -/
  val : ℕ
  deriving DecidableEq

local instance : PartialOrder Isolated where
  le := Eq
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun h => h.2 h.1.symm⟩

example : link (orderComplex Isolated).toPreAbstractSimplicialComplex {⟨0⟩} = ⊥ := by
  rw [← map_join_intervals_eq_link]
  let : IsEmpty {q : Isolated // q < ⟨0⟩} := ⟨fun q => q.property⟩
  let : IsEmpty {q : Isolated // ⟨0⟩ < q} := ⟨fun q => q.property⟩
  apply SetLike.ext
  intro s
  change s ∈ _ ↔ False
  constructor
  · rintro ⟨t, ht, _⟩
    obtain ⟨v, _⟩ := (mem_join_iff.mp ht).1
    exact isEmptyElim v
  · exact False.elim

end Antichain

-- Countably many unrelated vertices do not affect the actual finite middle link.
example : {(Sum.inl (0 : Fin 3)), Sum.inl 2} ∈
    link (orderComplex (Fin 3 ⊕ ℕ)).toPreAbstractSimplicialComplex {Sum.inl 1} := by
  apply mem_link_nonempty.mpr
  refine ⟨by simp, by simp, ?_⟩
  change ({Sum.inl 0, Sum.inl 2} ∪ {Sum.inl 1} : Finset (Fin 3 ⊕ ℕ)) ∈
    orderComplex (Fin 3 ⊕ ℕ)
  apply mem_orderComplex_iff'.mpr
  refine ⟨by simp, ?_⟩
  intro a ha b hb
  simp only [mem_union, mem_insert, mem_singleton] at ha hb
  rcases ha with (rfl | rfl) | rfl <;> rcases hb with (rfl | rfl) | rfl <;>
    simp only [Sum.inl_le_inl_iff] <;> decide

private def triangle : PreAbstractSimplicialComplex ℕ := simplex {0, 1, 2}

private def vertex : SetLike.Face triangle := ⟨{0}, by simp [triangle]⟩
private def edge : SetLike.Face triangle := ⟨{0, 1}, by simp [triangle]⟩
private def topFace : SetLike.Face triangle := ⟨{0, 1, 2}, by simp [triangle]⟩

-- Actual finite chains in the barycentric link, with the original face removed.
example : {edge, topFace} ∈
    link (barycentricSubdivision triangle).toPreAbstractSimplicialComplex {vertex} := by
  rw [barycentricSubdivision_eq_orderComplex]
  apply mem_link_nonempty.mpr
  refine ⟨by simp, ?_, ?_⟩
  · simp only [edge, vertex, topFace, disjoint_singleton_right, mem_insert, mem_singleton]
    decide
  · change ({edge, topFace} ∪ {vertex}) ∈ orderComplex (SetLike.Face triangle)
    apply mem_orderComplex_iff'.mpr
    refine ⟨by simp, ?_⟩
    intro a ha b hb
    simp only [mem_union, mem_insert, mem_singleton] at ha hb
    rcases ha with (rfl | rfl) | rfl <;> rcases hb with (rfl | rfl) | rfl <;>
      simp only [SetLike.face_le_iff] <;> decide

example : {vertex, topFace} ∈
    link (barycentricSubdivision triangle).toPreAbstractSimplicialComplex {edge} := by
  rw [barycentricSubdivision_eq_orderComplex]
  apply mem_link_nonempty.mpr
  refine ⟨by simp, ?_, ?_⟩
  · simp only [edge, vertex, topFace, disjoint_singleton_right, mem_insert, mem_singleton]
    decide
  · change ({vertex, topFace} ∪ {edge}) ∈ orderComplex (SetLike.Face triangle)
    apply mem_orderComplex_iff'.mpr
    refine ⟨by simp, ?_⟩
    intro a ha b hb
    simp only [mem_union, mem_insert, mem_singleton] at ha hb
    rcases ha with (rfl | rfl) | rfl <;> rcases hb with (rfl | rfl) | rfl <;>
      simp only [SetLike.face_le_iff] <;> decide

example : {vertex, edge} ∈
    link (barycentricSubdivision triangle).toPreAbstractSimplicialComplex {topFace} := by
  rw [barycentricSubdivision_eq_orderComplex]
  apply mem_link_nonempty.mpr
  refine ⟨by simp, ?_, ?_⟩
  · simp only [edge, vertex, topFace, disjoint_singleton_right, mem_insert, mem_singleton]
    decide
  · change ({vertex, edge} ∪ {topFace}) ∈ orderComplex (SetLike.Face triangle)
    apply mem_orderComplex_iff'.mpr
    refine ⟨by simp, ?_⟩
    intro a ha b hb
    simp only [mem_union, mem_insert, mem_singleton] at ha hb
    rcases ha with (rfl | rfl) | rfl <;> rcases hb with (rfl | rfl) | rfl <;>
      simp only [SetLike.face_le_iff] <;> decide

-- The actual original-face maps and all order-isomorphism laws remain available to consumers.
example (σ : SetLike.Face triangle) : Function.Injective (barycentricLinkVertex σ) :=
  barycentricLinkVertex_injective σ

example (σ : SetLike.Face triangle) (τ : {τ : SetLike.Face triangle // τ < σ}) :
    (strictSubfaceIso σ).symm ((strictSubfaceIso σ) τ) = τ :=
  (strictSubfaceIso σ).symm_apply_apply τ

example (σ : SetLike.Face triangle) (η : SetLike.Face (link triangle σ.val)) :
    (strictCofaceIso σ) ((strictCofaceIso σ).symm η) = η :=
  (strictCofaceIso σ).apply_symm_apply η

example (σ : SetLike.Face triangle) (a b : {τ : SetLike.Face triangle // σ < τ}) :
    (strictCofaceIso σ) a ≤ (strictCofaceIso σ) b ↔ a ≤ b :=
  (strictCofaceIso σ).le_iff_le

example : simplexBoundary vertex.val = (⊥ : PreAbstractSimplicialComplex ℕ) := by
  exact simplexBoundary_singleton 0

-- Vertex and edge original links are respectively a simplex edge and a singleton.
example : link triangle vertex.val = simplex ({1, 2} : Finset ℕ) := by
  change link (simplex {0, 1, 2}) {0} = _
  rw [link_simplex (by simp)]
  congr 1

example : link triangle edge.val = simplex ({2} : Finset ℕ) := by
  change link (simplex {0, 1, 2}) {0, 1} = _
  rw [link_simplex (by simp)]
  congr 1

-- At the top original face the link is native bottom, the augmented join unit.
example : link triangle topFace.val = ⊥ := by
  change link (simplex {0, 1, 2}) {0, 1, 2} = _
  rw [link_simplex (by simp), sdiff_self]
  exact simplex_empty

example : link (simplex {(0 : ℕ)}) {0} = ⊥ := by
  rw [link_simplex (by simp), sdiff_self]
  exact simplex_empty

-- The equality is consumed for all original faces, including the three cases above.
example (σ : SetLike.Face triangle) :
    link (barycentricSubdivision triangle).toPreAbstractSimplicialComplex {σ} =
      (join (barycentricSubdivision (simplexBoundary σ.val)).toPreAbstractSimplicialComplex
        (barycentricSubdivision (link triangle σ.val)).toPreAbstractSimplicialComplex).map
          (barycentricLinkVertex σ) := barycentric_vertexLink σ

-- On two distinct equivalent points, neither strict interval sees the other link vertex.
section EquivalentPreorder

/-- Two distinct vertices, equipped locally with the universal preorder in the obstruction. -/
public inductive EquivalentPoint
  | left
  | right
  deriving DecidableEq

open EquivalentPoint

local instance : Preorder EquivalentPoint where
  le _ _ := True
  lt _ _ := False
  lt_iff_le_not_ge _ _ := by simp
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

example : ¬ (left : EquivalentPoint) < right ∧ ¬ (right : EquivalentPoint) < left := by
  change ¬ False ∧ ¬ False
  simp

example : {right} ∈ link (orderComplex EquivalentPoint).toPreAbstractSimplicialComplex {left} := by
  apply mem_link_nonempty.mpr
  refine ⟨by simp, by simp, ?_⟩
  change ({right} ∪ {left} : Finset EquivalentPoint) ∈ orderComplex EquivalentPoint
  simpa using (pair_mem_orderComplex_iff right left).mpr (Or.inl trivial)

end EquivalentPreorder

end TauCeti.Examples.BarycentricLinks
