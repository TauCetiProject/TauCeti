/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.TriangleFilling
public import TauCeti.Geometry.Convex.PolyhedralComplex.Skeleton

/-!
# Triangular fillings transverse to a polyhedral complex

An apex for a family of fixed segments can be chosen in any nonempty open set. The filled
triangles avoid the codimension-at-least-three skeleton, and each intersection with a joint
is a single point in its relative interior. The sides from the apex to the fixed endpoints
avoid the entire codimension-at-least-two skeleton. In a convex open set containing the
original segments, the triangles give fillings inside that set.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/Filling/Basic.lean` in
[Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set Module

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)

private theorem disjoint_segment_skeleton_of_avoids {v z : V}
    (hv : v ∉ (C.codimensionGE 2).support)
    (hz : ∀ P : (C.codimensionGE 2).cells, z ∉ affineSpan ℝ (insert v (P : Set V))) :
    Disjoint (segment ℝ v z) (C.codimensionGE 2).support := by
  refine Set.disjoint_left.mpr fun p hp hps => ?_
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, _, rfl⟩ := hp
  by_cases ht : t = 0
  · exact hv (by simpa [ht] using hps)
  obtain ⟨P, hP, hpP⟩ := mem_support.mp hps
  exact (affineSpan ℝ P).lineMap_not_mem_of_not_mem_affineSpan_insert_of_ne_zero
    (by simpa only [affineSpan_insert_affineSpan] using hz ⟨P, hP⟩) ht
    (subset_affineSpan ℝ _ hpP)

/-- Apex positions are dense for fixed segments avoiding the codimension-two skeleton.
The two spokes of each triangle also avoid that skeleton. The filled triangle avoids the
codimension-three skeleton, and its plane is complementary to every joint it meets.
A countable family of other proper affine subspaces may be excluded from apex positions. -/
theorem dense_setOf_transverse_triangle_fillings {ι μ : Type*} [Countable ι] [Countable μ]
    (x y : ι → V)
    (hbase : ∀ a, Disjoint (segment ℝ (x a) (y a)) (C.codimensionGE 2).support)
    (A : μ → AffineSubspace ℝ V) (hA : ∀ j, A j ≠ ⊤) :
    Dense {z | (∀ j, z ∉ A j) ∧ ∀ a,
      Disjoint (segment ℝ (x a) z) (C.codimensionGE 2).support ∧
      Disjoint (segment ℝ (y a) z) (C.codimensionGE 2).support ∧
      Disjoint (convexHull ℝ {z, x a, y a}) (C.codimensionGE 3).support ∧
      ∀ J ∈ C.joints, (convexHull ℝ {z, x a, y a} ∩ J).Nonempty →
        IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ {z, x a, y a})} := by
  have := h.finiteDimensional
  let S := (C.codimensionGE 2).cells
  let B (v : V) (P : S) := affineSpan ℝ (insert v (P : Set V))
  have hdim (P : S) := (mem_cells_codimensionGE.mp P.property).2
  have hB (v : V) (P : S) : B v P ≠ ⊤ := by
    simpa only [B, affineSpan_insert_affineSpan] using
      (affineSpan ℝ (P : Set V)).affineSpan_insert_ne_top_of_finrank (by have := hdim P; omega) v
  let E : μ ⊕ ((ι × S) ⊕ (ι × S)) → AffineSubspace ℝ V := Sum.elim A
    (Sum.elim (fun a => B (x a.1) a.2) (fun a => B (y a.1) a.2))
  have hE : ∀ j, E j ≠ ⊤ := by
    rintro (j | a | a)
    · exact hA j
    · exact hB _ a.2
    · exact hB _ a.2
  refine (TauCeti.dense_setOf_transverse_triangle_fillings x y (fun P : S => (P : Set V))
    hdim (fun a P => (hbase a).mono_right (subset_support P.property)) E hE).mono ?_
  rintro z ⟨hzE, hz⟩
  refine ⟨fun j => hzE (.inl j), fun a => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact C.disjoint_segment_skeleton_of_avoids
      ((hbase a).notMem_of_mem_left (left_mem_segment ℝ _ _))
      (fun P => hzE (.inr (.inl (a, P))))
  · exact C.disjoint_segment_skeleton_of_avoids
      ((hbase a).notMem_of_mem_left (right_mem_segment ℝ _ _))
      (fun P => hzE (.inr (.inr (a, P))))
  · refine Set.disjoint_left.mpr fun w hw hws => ?_
    obtain ⟨P, hP, hwP⟩ := mem_support.mp hws
    have hP' := C.cells_codimensionGE_antitone (by decide : 2 ≤ 3) hP
    rcases hz a ⟨P, hP'⟩ with hd | ⟨he, _⟩
    · exact hd.notMem_of_mem_left hw hwP
    · have hd : finrank ℝ (affineSpan ℝ P).direction + 3 ≤ finrank ℝ V :=
        (mem_cells_codimensionGE.mp hP).2
      have he' : finrank ℝ (affineSpan ℝ P).direction + 2 = finrank ℝ V := he
      omega
  · intro J hJ hmeet
    have hJS := C.cellsOfCodimension_subset_cells_codimensionGE 2 hJ
    exact ((hz a ⟨J, hJS⟩).resolve_left (not_disjoint_iff_nonempty_inter.mpr hmeet)).2

/-- A transverse triangle avoiding the higher skeleton meets a joint in at most one point.
If the intersection is nonempty, its point is in the relative interior of the joint. -/
theorem inter_joint_eq_singleton_of_isCompl {x y z : V} {J : Set V} (hJ : J ∈ C.joints)
    (havoid : Disjoint (convexHull ℝ {z, x, y}) (C.codimensionGE 3).support)
    (hcomp : IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ {z, x, y}))
    (hmeet : (convexHull ℝ {z, x, y} ∩ J).Nonempty) :
    ∃ p ∈ intrinsicInterior ℝ J, convexHull ℝ {z, x, y} ∩ J = {p} := by
  obtain ⟨p, hpT, hpJ⟩ := hmeet
  have hspan : convexHull ℝ {z, x, y} ⊆ (affineSpan ℝ {z, x, y} : Set V) :=
    convexHull_subset_affineSpan _
  have hsub : convexHull ℝ {z, x, y} ∩ J ⊆
      (affineSpan ℝ J : Set V) ∩ (affineSpan ℝ {z, x, y} : Set V) :=
    fun _ hq => ⟨subset_affineSpan ℝ _ hq.2, hspan hq.1⟩
  obtain ⟨q, hq⟩ := AffineSubspace.inter_eq_singleton_of_nonempty_of_isCompl
    ⟨p, subset_affineSpan ℝ _ hpJ⟩ ⟨p, hspan hpT⟩
    (by simpa only [direction_affineSpan] using hcomp)
  have hpq : p = q := mem_singleton_iff.mp (hq ▸ hsub ⟨hpT, hpJ⟩)
  subst q
  have hsingle : convexHull ℝ {z, x, y} ∩ J ⊆ {p} := hq ▸ hsub
  refine ⟨p, ?_, Subset.antisymm hsingle (singleton_subset_iff.mpr ⟨hpT, hpJ⟩)⟩
  rw [← intrinsicClosure_sdiff_intrinsicFrontier]
  exact ⟨subset_intrinsicClosure hpJ, fun hpF => havoid.notMem_of_mem_left hpT
    (C.intrinsicFrontier_subset_support_codimensionGE_succ
      (C.cellsOfCodimension_subset_cells_codimensionGE 2 hJ) hpF)⟩

end TauCeti.FinitePolyhedralComplex
