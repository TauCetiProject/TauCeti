/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Between
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Transversality from the edges of a triangle

A translate of a codimension-two subspace meeting a filled triangle meets an edge
unless the direction of the triangle complements the subspace. The quotient by the
subspace reduces the noncomplementary case to the convex hull of three collinear
points. The result also applies to degenerate triangles.

This is the triangle-edge principle from `Mei/Geometry/Affine/Triangle/Transverse.lean`
in [Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set Module

section OrderedField

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- The convex hull of three collinear points is the union of their segments. -/
theorem Collinear.convexHull_triple_eq_union_segments {a b c : V}
    (h : Collinear K ({a, b, c} : Set V)) :
    convexHull K ({a, b, c} : Set V) = segment K a b ∪ segment K b c ∪ segment K c a := by
  apply subset_antisymm
  swap
  · exact union_subset (union_subset (segment_subset_convexHull (by simp) (by simp))
      (segment_subset_convexHull (by simp) (by simp)))
      (segment_subset_convexHull (by simp) (by simp))
  rcases h.wbtw_or_wbtw_or_wbtw with habc | hbca | hcab
  · have hs : ({a, b, c} : Set V) ⊆ segment K a c := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨left_mem_segment _ _ _, habc.mem_segment, right_mem_segment _ _ _⟩
    apply (convexHull_min hs (convex_segment _ _)).trans
    rw [segment_symm K a c]
    exact subset_union_right
  · have hs : ({a, b, c} : Set V) ⊆ segment K b a := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _, hbca.mem_segment⟩
    exact (convexHull_min hs (convex_segment _ _)).trans (by
      rw [segment_symm K b a]
      exact subset_union_left.trans subset_union_left)
  · have hs : ({a, b, c} : Set V) ⊆ segment K c b := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hcab.mem_segment, right_mem_segment _ _ _, left_mem_segment _ _ _⟩
    exact (convexHull_min hs (convex_segment _ _)).trans (by
      rw [segment_symm K c b]
      exact subset_union_right.trans subset_union_left)

/-- If a filled triangle meets a translate of a codimension-two subspace and its direction
does not complement the subspace, one of its edges meets the same translate. -/
theorem Submodule.exists_mem_segment_sub_mem_of_not_isCompl [FiniteDimensional K V]
    (W : Submodule K V) (hdim : finrank K W + 2 = finrank K V) {a b c p : V}
    (hp : p ∈ convexHull K ({a, b, c} : Set V))
    (hW : ¬ IsCompl W (vectorSpan K ({a, b, c} : Set V))) :
    ∃ z ∈ segment K a b ∪ segment K b c ∪ segment K c a, z - p ∈ W := by
  let f : V →ᵃ[K] V ⧸ W := W.mkQ.toAffineMap
  let D := vectorSpan K ({a, b, c} : Set V)
  have hmap : D.map W.mkQ = vectorSpan K ({f a, f b, f c} : Set (V ⧸ W)) := by
    simpa only [f, D, LinearMap.toAffineMap_linear, image_insert_eq, image_singleton] using
      f.map_vectorSpan (s := ({a, b, c} : Set V))
  have hcol : Collinear K ({f a, f b, f c} : Set (V ⧸ W)) := by
    rw [collinear_iff_finrank_le_one, ← hmap]
    by_contra! hlarge
    have hdimQ := W.finrank_quotient_add_finrank
    have hspan : D.map W.mkQ = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have := Submodule.finrank_le (D.map W.mkQ)
      omega)
    have hD : finrank K D ≤ 2 := by
      let v : Fin 3 → V := ![a, b, c]
      have hrange : range v = {a, b, c} := by
        ext u
        simp [v, or_comm, or_left_comm]
      -- Expose the vertex set in the dimension bound and its submodule instances.
      change finrank K (vectorSpan K ({a, b, c} : Set V)) ≤ 2
      rw [← hrange]
      exact finrank_vectorSpan_range_le K v (n := 2) (by decide)
    exact hW (Submodule.isCompl_of_codisjoint_of_finrank_le (S := D)
      (codisjoint_iff.mpr ((W.map_mkQ_eq_top D).mp hspan)) (by omega))
  have hp' : f p ∈ convexHull K ({f a, f b, f c} : Set (V ⧸ W)) := by
    simpa only [f.image_convexHull, image_insert_eq, image_singleton] using
      (mem_image_of_mem f hp)
  have hz : f p ∈ f '' (segment K a b ∪ segment K b c ∪ segment K c a) := by
    rwa [image_union, image_union, image_segment, image_segment, image_segment,
      ← hcol.convexHull_triple_eq_union_segments]
  obtain ⟨z, hz, heq⟩ := hz
  refine ⟨z, hz, ?_⟩
  rw [← W.ker_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact heq

end OrderedField

/-- A point in a filled triangle that misses all three edges belongs to its relative interior.
The edges cover the whole triangle in the collinear case. -/
theorem TauCeti.mem_intrinsicInterior_convexHull_triple_of_notMem_edges
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b c p : V}
    (hp : p ∈ convexHull ℝ {a, b, c})
    (hedges : p ∉ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) :
    p ∈ intrinsicInterior ℝ (convexHull ℝ {a, b, c}) := by
  have hind : AffineIndependent ℝ (![a, b, c] : Fin 3 → V) :=
    affineIndependent_iff_not_collinear_set.mpr fun hcol =>
      hedges (hcol.convexHull_triple_eq_union_segments ▸ hp)
  let s : Affine.Triangle ℝ V := ⟨![a, b, c], hind⟩
  have hrange : range s.points = {a, b, c} := Matrix.range_cons_cons_cons_empty a b c ![]
  rw [← hrange, s.convexHull_eq_closedInterior, s.closedInterior_eq_interior_union] at hp
  rw [← hrange, s.independent.mem_intrinsicInterior_convexHull_iff]
  rcases hp with ⟨w, hw, hwi, hwp⟩ | hp
  · exact ⟨w, fun j => (hwi j).1, hw, hwp⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp
  rw [← s.convexHull_range_comp_succAbove j, Fin.range_fin_two, convexHull_pair] at hj
  apply (hedges ?_).elim
  -- The face opposite each vertex is the segment between the other two vertices.
  fin_cases j
  · have hbc : p ∈ segment ℝ b c := by
      simpa only [Function.comp_apply, Fin.zero_eta, Fin.succAbove_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] using hj
    exact Or.inl (Or.inr hbc)
  · have hac : p ∈ segment ℝ a c := by
      simpa only [Function.comp_apply, Fin.mk_one, Fin.one_succAbove_zero, Fin.one_succAbove_one,
        s, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using hj
    exact Or.inr (segment_symm ℝ a c ▸ hac)
  · have hab : p ∈ segment ℝ a b := by
      have h2 : (2 : Fin 3) = Fin.last 2 := by decide
      simpa only [Function.comp_apply, Fin.reduceFinMk, h2, Fin.succAbove_last,
        Fin.castSucc_zero, Fin.castSucc_one, s, Matrix.cons_val_zero, Matrix.cons_val_one] using hj
    exact Or.inl (Or.inl hab)
