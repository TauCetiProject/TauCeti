/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Topology.Frontier

/-!
# The open simplex carrying a point of a geometric simplicial complex

The open simplices of a geometric simplicial complex `K`, the intrinsic interiors of the convex
hulls of its faces, partition its underlying space `|K|`: every point of `|K|` lies in the open
simplex of exactly one face of `K`, classically called its *carrier*
(`Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior`). More precisely, a point of a
simplex lies in the open simplex of one of the faces of that simplex
(`Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior`), and two faces whose
open simplices meet are equal (`Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior`).

Consequently, if every frontier point of a set `B` is a vertex of `K`, then every open simplex of
`K` lies in `B` or in its complement
(`Geometry.SimplicialComplex.intrinsicInterior_subset_or_subset_compl_of_frontier_subset_vertices`).

This is the cell structure through which two complexes with a common underlying space are compared
in `TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision.Basic`.

## Main results

* `Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior`: a point of a simplex
  lies in the open simplex of one of its faces.
* `Geometry.SimplicialComplex.intrinsicFrontier_convexHull_subset_iUnion`: the intrinsic frontier
  of a simplex is covered by the other simplices of the complex it contains.
* `Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior`: distinct faces have disjoint open
  simplices.
* `Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior`: every point of `|K|` lies in
  the open simplex of exactly one face.
* `Geometry.SimplicialComplex.intrinsicInterior_subset_or_subset_compl_of_frontier_subset_vertices`:
  a complex whose vertices include the frontier of a set `B` is compatible with `B`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (simplicial complexes and their open simplices).
-/

public section

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : SimplicialComplex ℝ E} {s t : Finset E} {x : E}

/-- Every point of a simplex of a geometric simplicial complex lies in the open simplex of one of
its faces. -/
theorem exists_mem_faces_subset_mem_intrinsicInterior (hs : s ∈ K.faces)
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ t ∈ K.faces, t ⊆ s ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨w, hw₀, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hx
  -- The face spanned by the vertices of positive weight.
  set t := s.filter fun y => w y ≠ 0
  have ht₁ : ∑ y ∈ t, w y = 1 := by rw [Finset.sum_filter_ne_zero, hw₁]
  have hts : t ⊆ s := Finset.filter_subset _ _
  have htne : t.Nonempty := Finset.nonempty_of_sum_ne_zero (ht₁ ▸ one_ne_zero)
  have ht : t ∈ K.faces := K.down_closed hs hts htne
  refine ⟨t, ht, hts, ?_⟩
  -- The convex hull of `t` is that of the affinely independent inclusion `t → E`.
  rw [← Finset.setOfPred_mem, ← Subtype.range_coe_subtype,
    (K.indep ht).mem_intrinsicInterior_convexHull_iff]
  have ht₁' : ∑ y : t, w y = 1 := by rw [Finset.sum_coe_sort t w, ht₁]
  refine ⟨fun y => w y, fun y => (hw₀ _ (Finset.mem_filter.1 y.property).1).lt_of_ne'
    (Finset.mem_filter.1 y.property).2, ht₁', ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ht₁',
    Finset.sum_coe_sort t fun y => w y • y]
  exact Finset.sum_filter_of_ne fun y _ hy => left_ne_zero_of_smul hy

/-- The intrinsic frontier of a simplex `s` of a geometric simplicial complex is covered by the
simplices of the complex contained in `s` other than `s` itself. -/
theorem intrinsicFrontier_convexHull_subset_iUnion (hs : s ∈ K.faces) :
    intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) ⊆
      ⋃ (t ∈ K.faces) (_ : t ≠ s ∧ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E)),
        convexHull ℝ (t : Set E) := by
  intro x hx
  have hcl : IsClosed (convexHull ℝ (s : Set E)) := s.finite_toSet.isClosed_convexHull ℝ
  rw [← hcl.sdiff_intrinsicInterior] at hx
  obtain ⟨t, ht, hts, hxt⟩ := exists_mem_faces_subset_mem_intrinsicInterior hs hx.1
  exact mem_iUnion₂.2 ⟨t, ht, mem_iUnion.2 ⟨⟨fun h => hx.2 (h ▸ hxt),
    convexHull_mono (Finset.coe_subset.2 hts)⟩, intrinsicInterior_subset hxt⟩⟩

/-- If a point of the relative interior of a face belongs to another closed face, then the
first face's vertices are contained in the second face's vertices. -/
theorem subset_of_mem_intrinsicInterior_of_mem_convexHull (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxt : x ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  rw [← Finset.setOfPred_mem, ← Subtype.range_coe_subtype,
    (K.indep hs).mem_intrinsicInterior_convexHull_iff] at hxs
  obtain ⟨w, hw₀, hw₁, rfl⟩ := hxs
  obtain ⟨w, rfl⟩ := Subtype.val_injective.surjective_comp_right w
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hxt
  simp only [Function.comp_apply, Finset.sum_coe_sort s w,
    Finset.sum_coe_sort s fun y => w y • y] at hw₁ hxt
  exact fun y hy => mem_of_sum_smul_mem_convexHull hs ht (fun v hv => (hw₀ ⟨v, hv⟩).le) hw₁ hxt hy
    (hw₀ ⟨y, hy⟩).ne'

/-- **The open simplices of a complex are disjoint.** A point lies in the intrinsic interior of
at most one simplex of a geometric simplicial complex. -/
theorem eq_of_mem_intrinsicInterior (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxt : x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E))) : s = t :=
  (subset_of_mem_intrinsicInterior_of_mem_convexHull hs ht hxs
    (intrinsicInterior_subset hxt)).antisymm
    (subset_of_mem_intrinsicInterior_of_mem_convexHull ht hs hxt (intrinsicInterior_subset hxs))

/-- Distinct faces of a geometric simplicial complex have disjoint open simplices. -/
theorem pairwise_disjoint_intrinsicInterior (K : SimplicialComplex ℝ E) :
    Pairwise fun s t : K.faces => Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
      (intrinsicInterior ℝ (convexHull ℝ (t : Set E))) := by
  intro s t hst
  exact Set.disjoint_left.mpr fun x hxs hxt =>
    hst (Subtype.ext (eq_of_mem_intrinsicInterior s.property t.property hxs hxt))

/-- The open simplex of a face outside a subcomplex misses the subcomplex's underlying space. -/
theorem disjoint_intrinsicInterior_space_of_not_mem {A : SimplicialComplex ℝ E}
    (hAK : A ≤ K) (hs : s ∈ K.faces) (hsA : s ∉ A.faces) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E))) A.space := by
  refine Set.disjoint_left.mpr fun x hxs hxA => ?_
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxA
  obtain ⟨u, hu, -, hxu⟩ := exists_mem_faces_subset_mem_intrinsicInterior ht hxt
  exact hsA (eq_of_mem_intrinsicInterior hs (hAK hu) hxs hxu ▸ hu)

/-- **The carrier of a point.** Every point of the underlying space of a geometric simplicial
complex lies in the open simplex of exactly one of its faces. -/
theorem existsUnique_mem_intrinsicInterior (hx : x ∈ K.space) :
    ∃! s, s ∈ K.faces ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  obtain ⟨t, ht, -, hxt⟩ := exists_mem_faces_subset_mem_intrinsicInterior hs hxs
  exact ⟨t, ⟨ht, hxt⟩, fun u ⟨hu, hxu⟩ => eq_of_mem_intrinsicInterior hu ht hxu hxt⟩

/-- **Compatibility from vertices.** If every frontier point of a set `B` is a vertex of a
geometric simplicial complex `K`, then every open simplex of `K` lies in `B` or in its complement.
An open simplex through a vertex is that vertex, and every other open simplex is a connected set
missing the frontier of `B`. -/
theorem intrinsicInterior_subset_or_subset_compl_of_frontier_subset_vertices {B : Set E}
    (hB : frontier B ⊆ K.vertices) (hs : s ∈ K.faces) :
    intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ B ∨
      intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ Bᶜ := by
  by_cases h : Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E))) (frontier B)
  · exact ((convex_convexHull ℝ _).intrinsicInterior.isPreconnected
      |>.subset_interior_or_subset_compl_closure h).imp (·.trans interior_subset)
        (·.trans (compl_subset_compl.2 subset_closure))
  · obtain ⟨x, hxs, hxB⟩ := not_disjoint_iff.1 h
    obtain rfl : s = {x} := eq_of_mem_intrinsicInterior hs (hB hxB) hxs (by simp)
    by_cases hx : x ∈ B
    · exact .inl (by simpa using hx)
    · exact .inr (by simpa using hx)

end Geometry.SimplicialComplex
