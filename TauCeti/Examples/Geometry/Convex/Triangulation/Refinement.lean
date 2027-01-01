/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Triangulation.Refinement

/-!
# Example: the canonical refinement depends on the order of the vertices

The second dilate of a tetrahedron with vertices `w 0, w 1, w 2, w 3` is cut by its canonical
refinement into four corner tetrahedra and an octahedron with vertices `w i + w j`, which is divided
along one of its diagonals. This diagonal joins `w 0 + w 2` and `w 1 + w 3`
(`TauCeti.Examples.CanonicalRefinement.diagonal_mem_faces`), and the diagonal joining `w 0 + w 1`
and `w 2 + w 3` is not a face (`TauCeti.Examples.CanonicalRefinement.diagonal_notMem_faces`).
Exchanging `w 1` and `w 2` exchanges the two diagonals, so the canonical refinement depends on the
order of the vertices (`TauCeti.Examples.CanonicalRefinement.canonicalRefinement_swap_ne`).

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §4.2.
-/

public section

open Finset Geometry TauCeti.TopologicalCombinatorics

namespace TauCeti.Examples.CanonicalRefinement

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [DecidableEq E] {K : SimplicialComplex 𝕜 E} {w : Fin 4 ↪ E}

/-- The segment from `w 0 + w 2` to `w 1 + w 3` is a face of the canonical refinement at scale `2`
of a complex with the tetrahedron `w 0, w 1, w 2, w 3`. -/
theorem diagonal_mem_faces (hw : univ.image w ∈ K.faces) :
    {w 0 + w 2, w 1 + w 3} ∈ (K.canonicalRefinement w 2).faces := by
  -- the partial sums `1, 1, 2, 2` of the first point exceed those `0, 1, 1, 2` of the second by at
  -- most `1`
  have hle : ∀ j : Fin 4, ∑ i ∈ Iic j, (![0, 1, 0, 1] : Fin 4 → ℤ) i ≤
      ∑ i ∈ Iic j, (![1, 0, 1, 0] : Fin 4 → ℤ) i ∧ ∑ i ∈ Iic j, (![1, 0, 1, 0] : Fin 4 → ℤ) i ≤
        ∑ i ∈ Iic j, (![0, 1, 0, 1] : Fin 4 → ℤ) i + 1 := by decide
  obtain ⟨c, hc, hsc⟩ := (exists_mem_kuhnCells_subset_kuhnCellVertices_iff (n := 3) two_pos
    (s := {![1, 0, 1, 0], ![0, 1, 0, 1]})).2 ⟨by
      simp [insert_subset_iff, Fin.forall_fin_succ, Fin.sum_univ_four], by
      simp only [forall_mem_insert, mem_singleton, forall_eq]
      exact ⟨⟨.inl fun _ ↦ ⟨le_rfl, by simp⟩, .inr hle⟩, .inl hle, .inl fun _ ↦ ⟨le_rfl, by simp⟩⟩⟩
  refine SimplicialComplex.mem_faces_canonicalRefinement.2
    ⟨{![1, 0, 1, 0], ![0, 1, 0, 1]}, mem_kuhnComplex_faces.2 ⟨by simp, c, hc, ?_⟩,
      ⟨_, hw, fun _ _ i _ ↦ mem_image_of_mem w (mem_univ i)⟩, by simp [Fin.sum_univ_four]⟩
  simp only [insert_subset_iff, singleton_subset_iff] at hsc ⊢
  refine ⟨mem_kuhnSimplex.2 ⟨_, hsc.1, ?_⟩, mem_kuhnSimplex.2 ⟨_, hsc.2, ?_⟩⟩ <;>
    simp [funext_iff, Fin.forall_fin_succ]

/-- The segment from `w 0 + w 1` to `w 2 + w 3` is not a face of the canonical refinement at scale
`2`: it crosses the other diagonal in their midpoints. -/
theorem diagonal_notMem_faces (hw : univ.image w ∈ K.faces) :
    {w 0 + w 1, w 2 + w 3} ∉ (K.canonicalRefinement w 2).faces := by
  intro h
  have hmid (a b : E) : (2⁻¹ : 𝕜) • a + (2⁻¹ : 𝕜) • b ∈
      convexHull 𝕜 (({a, b} : Finset E) : Set E) := by
    simpa only [coe_pair, convexHull_pair, midpoint_eq_smul_add, invOf_eq_inv, smul_add] using
      midpoint_mem_segment (𝕜 := 𝕜) a b
  have hx := (K.canonicalRefinement w 2).inter_subset_convexHull h (diagonal_mem_faces hw)
    ⟨hmid _ _, by convert hmid (w 0 + w 2) (w 1 + w 3) using 1; module⟩
  -- the two diagonals have no common vertex
  have hne {i j : Fin 4} (hij : i ≠ j) : w i ≠ w j := w.injective.ne hij
  rw [Set.eq_empty_of_forall_notMem (s := _ ∩ _), convexHull_empty] at hx
  · exact hx
  · simp only [coe_pair, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ ⟨rfl | rfl, h | h⟩
    · exact hne (by decide : (1 : Fin 4) ≠ 2) (add_left_cancel h)
    · exact hne (by decide : (0 : Fin 4) ≠ 3) (add_right_cancel (h.trans (add_comm _ _)))
    · exact hne (by decide : (3 : Fin 4) ≠ 0) (add_right_cancel ((add_comm _ _).trans h))
    · exact hne (by decide : (2 : Fin 4) ≠ 1) (add_right_cancel h)

/-- The canonical refinements at scale `2` for two orders of the vertices of a tetrahedron are
different. -/
theorem canonicalRefinement_swap_ne (hw : univ.image w ∈ K.faces) :
    K.canonicalRefinement ((Equiv.swap 1 2).toEmbedding.trans w) 2 ≠ K.canonicalRefinement w 2 := by
  intro h
  have hw' : univ.image ((Equiv.swap 1 2).toEmbedding.trans w) ∈ K.faces := by
    rwa [Function.Embedding.coe_trans, ← image_image, Equiv.coe_toEmbedding, image_univ_equiv]
  -- the diagonal from `w 0 + w 2` to `w 1 + w 3` for the exchanged order is the other diagonal
  have h' := diagonal_mem_faces hw'
  simp only [h, Function.Embedding.coe_trans, Equiv.coe_toEmbedding, Function.comp_apply,
    Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false] at h'
  exact diagonal_notMem_faces hw h'

end TauCeti.Examples.CanonicalRefinement
