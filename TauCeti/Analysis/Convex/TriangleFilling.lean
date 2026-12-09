/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Affine.Generic
public import TauCeti.Analysis.Convex.Join

/-!
# Generic triangular fillings

Fixed segments avoiding countably many sets of codimension at least two admit a common dense
set of cone vertices. The resulting filled triangles miss the sets of codimension at least
three and meet the codimension-two sets only in complementary affine planes. A base edge
tangent to a codimension-two set cannot give a complementary plane and its filling misses the
set entirely. The avoidance hypothesis only concerns the sets themselves.

Adapted from `Mei/Geometry/Affine/Triangle/{Filling,Transverse}.lean` in
[Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set Module

namespace TauCeti

section Algebraic

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- For a fixed edge disjoint from a set of codimension at least two, a proper affine subspace
contains all apex positions whose filled triangle meets the set without a complementary
two-dimensional direction. If the set has larger codimension, every apex outside the
exceptional subspace gives a disjoint filling. -/
theorem exists_affineSubspace_triangle_disjoint_or_isCompl {x y : V} {S : Set V}
    (hdim : finrank 𝕜 (affineSpan 𝕜 S).direction + 2 ≤ finrank 𝕜 V)
    (hbase : Disjoint (segment 𝕜 x y) S) :
    ∃ B : AffineSubspace 𝕜 V, B ≠ ⊤ ∧ ∀ z ∉ B,
      Disjoint (convexHull 𝕜 {z, x, y}) S ∨
        (finrank 𝕜 (affineSpan 𝕜 S).direction + 2 = finrank 𝕜 V ∧
          IsCompl (affineSpan 𝕜 S).direction (vectorSpan 𝕜 {z, x, y})) := by
  have hbase' : Disjoint (convexHull 𝕜 {x, y}) S := by simpa only [convexHull_pair] using hbase
  rcases hdim.lt_or_eq with hlt | heq
  · refine ⟨affineSpan 𝕜 ({x, y} ∪ S), ?_, fun z hz => .inl
      (hbase'.convexHull_insert_of_notMem_affineSpan hz)⟩
    simpa only [AffineSubspace.span_union, AffineSubspace.affineSpan_coe] using
      (affineSpan 𝕜 S).affineSpan_pair_union_ne_top_of_finrank hlt x y
  by_cases hv : y - x ∈ (affineSpan 𝕜 S).direction
  · let B := affineSpan 𝕜 (insert x S)
    have hB : B ≠ ⊤ := by
      simpa only [B, affineSpan_insert_affineSpan] using
        (affineSpan 𝕜 S).affineSpan_insert_ne_top_of_finrank (by omega) x
    have hx : x ∈ B := subset_affineSpan 𝕜 _ (mem_insert _ _)
    have hdir := AffineSubspace.direction_le (affineSpan_mono 𝕜 (subset_insert x S))
    have hy : y ∈ B := by
      simpa only [vadd_eq_add, sub_add_cancel] using
        AffineSubspace.vadd_mem_of_mem_direction (hdir hv) hx
    have hle : affineSpan 𝕜 ({x, y} ∪ S) ≤ B := by
      refine affineSpan_le.mpr (union_subset ?_ ?_)
      · exact insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
      · exact (subset_insert x S).trans (subset_affineSpan 𝕜 _)
    exact ⟨B, hB, fun z hz => .inl
      (hbase'.convexHull_insert_of_notMem_affineSpan fun hw => hz (hle hw))⟩
  · -- The edge contributes one direction modulo the obstacle. Exclude its span there.
    let W := (affineSpan 𝕜 S).direction ⊔ 𝕜 ∙ (y - x)
    have hW : finrank 𝕜 W = finrank 𝕜 (affineSpan 𝕜 S).direction + 1 :=
      Submodule.finrank_sup_span_singleton hv
    refine ⟨AffineSubspace.mk' x W, ?_, fun z hz => .inr ⟨heq, ?_⟩⟩
    · intro he
      have htop : W = ⊤ := by
        simpa only [AffineSubspace.direction_mk', AffineSubspace.direction_top] using
          congrArg AffineSubspace.direction he
      rw [htop, finrank_top] at hW
      omega
    have hw : z - x ∉ W := by simpa only [AffineSubspace.mem_mk', vsub_eq_sub] using hz
    have hplane : vectorSpan 𝕜 {z, x, y} = (𝕜 ∙ (y - x)) ⊔ 𝕜 ∙ (z - x) := by
      rw [vectorSpan_eq_span_vsub_set_right 𝕜 (by simp : x ∈ ({z, x, y} : Set V))]
      simp [Submodule.span_insert, sup_comm]
    have hcomp : IsCompl W (𝕜 ∙ (z - x)) := by
      refine ⟨Submodule.disjoint_span_singleton_of_notMem hw, codisjoint_iff.mpr ?_⟩
      apply Submodule.eq_top_of_finrank_eq
      rw [Submodule.finrank_sup_span_singleton hw, hW]
      exact heq
    rw [hplane]
    exact (Submodule.disjoint_span_singleton_of_notMem hv).isCompl_sup_right_of_isCompl_sup_left
      hcomp

end Algebraic

variable {V ι κ μ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Countable ι] [Countable κ] [Countable μ]

/-- A dense set of common apex positions gives transverse triangular fillings of fixed
segments. The apex can also avoid any countable family of proper affine subspaces. -/
theorem dense_setOf_transverse_triangle_fillings (x y : ι → V) (S : κ → Set V)
    (hdim : ∀ j, finrank ℝ (affineSpan ℝ (S j)).direction + 2 ≤ finrank ℝ V)
    (hbase : ∀ a j, Disjoint (segment ℝ (x a) (y a)) (S j))
    (A : μ → AffineSubspace ℝ V) (hA : ∀ j, A j ≠ ⊤) :
    Dense {z | (∀ j, z ∉ A j) ∧ ∀ a j,
      Disjoint (convexHull ℝ {z, x a, y a}) (S j) ∨
        (finrank ℝ (affineSpan ℝ (S j)).direction + 2 = finrank ℝ V ∧
          IsCompl (affineSpan ℝ (S j)).direction (vectorSpan ℝ {z, x a, y a}))} := by
  choose B hB htrans using fun aj : ι × κ =>
    exists_affineSubspace_triangle_disjoint_or_isCompl (hdim aj.2) (hbase aj.1 aj.2)
  refine (AffineSubspace.dense_genericLocus (Sum.elim B A) ?_).mono ?_
  · rintro (aj | j)
    · exact hB aj
    · exact hA j
  · intro z hz
    have hz' := AffineSubspace.mem_genericLocus.mp hz
    exact ⟨fun j => hz' (.inr j), fun a j => htrans (a, j) z (hz' (.inl (a, j)))⟩

end TauCeti
