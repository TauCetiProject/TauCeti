/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.StdSimplex.Combination
import TauCeti.Combinatorics.TopologicalCombinatorics.Triangulation

/-!
# Complexes containing the canonical cells of a dilated simplex

Let `v 0, …, v k` be points. The cells of the canonical triangulation of the dilate
`N • conv {v 0, …, v k}` are the images of the Kuhn cells
(`TauCeti.TopologicalCombinatorics.kuhnCells`) under `x ↦ ∑ i, x i • v i`. If a geometric simplicial
complex has all these cells among its faces, it induces the canonical triangulation on the dilate:
its faces there are the nonempty faces of the cells, and those with at least `k + 1` vertices are
the cells.

Refinements of a dilated triangulation that lower the index of some simplices are canonical on the
dilates of the others: there the canonical cells are prescribed as faces. The results here show that
such a refinement has no further simplices in these dilates, so that their indices can be read off
from the canonical cells.

## Main statements

* `TauCeti.TopologicalCombinatorics.smul_convexHull_range_eq_biUnion_kuhnCells`: the canonical cells
  cover the dilated simplex, for any points `v i`.
* `Geometry.SimplicialComplex.mem_faces_and_subset_smul_convexHull_iff`: the faces in the dilate of
  a complex containing the canonical cells.
* `Geometry.SimplicialComplex.exists_mem_kuhnCells_eq_image`: such a face with at least `k + 1`
  vertices is a canonical cell.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Definition 4.9,
  Lemma 4.10 and the proofs of Theorem 4.19 and Corollary 4.23.
-/

public section

open Finset TauCeti.TopologicalCombinatorics
open scoped Pointwise

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [DecidableEq E] {k N : ℕ}

/-- **The canonical cells cover the dilated simplex.** For `N > 0`, the `N`-th dilate of the convex
hull of the points `v i` is the union of the convex hulls of the images of the Kuhn cells under
`x ↦ ∑ i, x i • v i`. The points `v i` need not be affinely independent. -/
theorem TauCeti.TopologicalCombinatorics.smul_convexHull_range_eq_biUnion_kuhnCells (hN : 0 < N)
    (v : Fin (k + 1) → E) :
    (N : 𝕜) • convexHull 𝕜 (Set.range v) = ⋃ c ∈ kuhnCells k N,
      convexHull 𝕜 ((kuhnCellVertices c).image fun x ↦ ∑ i, x i • v i : Set E) := by
  have hN' : (0 : 𝕜) < N := Nat.cast_pos.2 hN
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun c hc ↦
    convexHull_min ?_ ((convex_convexHull 𝕜 _).smul _))
  · rintro _ ⟨p, hp, rfl⟩
    rw [← Set.image_univ, TauCeti.mem_convexHull_image_iff_exists_stdSimplex] at hp
    obtain ⟨a, -, rfl⟩ := hp
    have ha : ∑ i, a.weights i = 1 := by
      rw [← a.total, Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    obtain ⟨c, hc, hac⟩ := exists_mem_kuhnCells_mem_convexHull (𝕜 := 𝕜) (x := (N : 𝕜) • ⇑a.weights)
      hN (fun i ↦ mul_nonneg hN'.le (a.nonneg i)) (by simp [← mul_sum, ha])
    -- the linear map `L` carries the Kuhn cell to the canonical cell
    let L := Fintype.linearCombination 𝕜 v
    have hcell : ((kuhnCellVertices c).image fun x ↦ ∑ i, x i • v i : Set E) =
        L '' (kuhnSimplex 𝕜 c : Set (Fin (k + 1) → 𝕜)) := by
      ext p
      simp [L, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
    refine Set.mem_biUnion hc ?_
    rw [hcell, ← L.image_convexHull]
    refine ⟨_, hac, ?_⟩
    simp [L, Fintype.linearCombination_apply, Finsupp.sum_fintype]
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    obtain ⟨hpos, hsum⟩ := mem_simplexGrid.1 (mem_kuhnCells_iff_kuhnCellVertices_subset.1 hc hx)
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hN'.ne', smul_sum]
    simp only [← Int.cast_smul_eq_zsmul 𝕜, smul_smul]
    refine (convex_convexHull 𝕜 _).sum_mem
      (fun i _ ↦ mul_nonneg (inv_nonneg.2 hN'.le) (Int.cast_nonneg (hpos i))) ?_
      fun i _ ↦ subset_convexHull 𝕜 _ (Set.mem_range_self i)
    rw [← mul_sum, ← Int.cast_sum, hsum, Int.cast_natCast, inv_mul_cancel₀ hN'.ne']

namespace Geometry.SimplicialComplex

variable {K : SimplicialComplex 𝕜 E} {v : Fin (k + 1) → E} {t : Finset E}

/-- If all canonical cells of the `N`-th dilate of the simplex with vertices `v i` are faces of a
complex `K`, the faces of `K` with vertices in the dilate are the nonempty subsets of these cells:
`K` induces the canonical triangulation there. -/
theorem mem_faces_and_subset_smul_convexHull_iff (hN : 0 < N)
    (hK : ∀ c ∈ kuhnCells k N, ((kuhnCellVertices c).image fun x ↦ ∑ i, x i • v i) ∈ K.faces) :
    t ∈ K.faces ∧ (t : Set E) ⊆ (N : 𝕜) • convexHull 𝕜 (Set.range v) ↔
      t.Nonempty ∧ ∃ c ∈ kuhnCells k N, t ⊆ (kuhnCellVertices c).image fun x ↦ ∑ i, x i • v i := by
  have hcover := smul_convexHull_range_eq_biUnion_kuhnCells (𝕜 := 𝕜) hN v
  refine ⟨fun ⟨ht, htv⟩ ↦ ⟨K.nonempty_of_mem_faces ht, ?_⟩, fun ⟨hne, c, hc, htc⟩ ↦
    ⟨K.down_closed (hK c hc) htc hne, fun x hx ↦ hcover ▸ Set.mem_biUnion hc
      (subset_convexHull 𝕜 _ (htc hx))⟩⟩
  obtain ⟨_, ⟨c, hc, rfl⟩, htc⟩ := K.exists_mem_subset_of_convexHull_subset_biUnion
    (S := (fun c ↦ (kuhnCellVertices c).image fun x ↦ ∑ i, x i • v i) '' (kuhnCells k N : Set _))
    (by rintro _ ⟨c, hc, rfl⟩; exact hK c hc) ht (by
      rw [Set.biUnion_image]
      exact (convexHull_min htv ((convex_convexHull 𝕜 _).smul _)).trans hcover.subset)
  exact ⟨c, hc, htc⟩

/-- If all canonical cells of the `N`-th dilate of the simplex with vertices `v 0, …, v k` are faces
of a complex `K`, every face of `K` with vertices in the dilate and at least `k + 1` vertices is one
of these cells. -/
theorem exists_mem_kuhnCells_eq_image (hN : 0 < N)
    (hK : ∀ c ∈ kuhnCells k N, ((kuhnCellVertices c).image fun x ↦ ∑ i, x i • v i) ∈ K.faces)
    (ht : t ∈ K.faces) (htv : (t : Set E) ⊆ (N : 𝕜) • convexHull 𝕜 (Set.range v))
    (hcard : k + 1 ≤ #t) :
    ∃ c ∈ kuhnCells k N, t = (kuhnCellVertices c).image fun x ↦ ∑ i, x i • v i := by
  obtain ⟨-, c, hc, htc⟩ := (mem_faces_and_subset_smul_convexHull_iff hN hK).1 ⟨ht, htv⟩
  exact ⟨c, hc, eq_of_subset_of_card_le htc
    (card_image_le.trans ((card_kuhnCellVertices c).trans_le hcard))⟩

end Geometry.SimplicialComplex
