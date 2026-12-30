/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Projection
public import TauCeti.Analysis.SierpinskiGasket.LevelGraph
import TauCeti.Analysis.SierpinskiGasket.Neighbors
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Hutchinson

/-!
# Symmetries of the Sierpiński gasket

An affine map `σ` of the plane that sends corners to corners, `σ pᵢ = p_(π i)`, carries the cell map
`Fᵢ` to `F_(π i)` (`map_cellMap_of_corner`), hence the map `F_w` of a word `w` to that of the word
`π w` (`map_wordMap_of_corner`). If `π` is a permutation, then `σ` is a symmetry of the gasket: it
maps the vertex set `V_m` and the edge set of each level and every attractor onto themselves
(`image_vertices_of_corner`, `image_edges_of_corner`, `image_eq_of_isAttractor_of_corner`).

The reflection in the perpendicular bisector of the side joining `pᵢ` and `pⱼ` is a symmetry: it
exchanges `pᵢ` and `pⱼ` and fixes the third corner (`reflection_perpBisector_corner`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755.
-/

public section

open Set

namespace TauCeti.SierpinskiGasket

variable {σ : Plane →ᵃ[ℝ] Plane}

/-- An affine map sending each corner `pᵢ` to `p_(π i)` carries the cell map `Fᵢ` to `F_(π i)`.
Here `π` need not be a permutation. -/
theorem map_cellMap_of_corner {π : Fin 3 → Fin 3} (hσ : ∀ i, σ (corner i) = corner (π i))
    (i : Fin 3) (x : Plane) :
    σ (cellMap i x) = cellMap (π i) (σ x) := by
  rw [cellMap_apply, cellMap_apply, σ.map_midpoint, hσ]

/-- `map_cellMap_of_corner` in the form used by the general lemmas on iterated function systems. -/
private theorem semiconj_sierpinskiIFS_of_corner {π : Fin 3 → Fin 3}
    (hσ : ∀ i, σ (corner i) = corner (π i)) (i : Fin 3) :
    Function.Semiconj σ (sierpinskiIFS i) (sierpinskiIFS (π i)) := fun x ↦ by
  simpa only [sierpinskiIFS_apply] using map_cellMap_of_corner hσ i x

/-- An affine map sending each corner `pᵢ` to `p_(π i)` carries the map `F_w` of a word to that of
the word `π w`. Here `π` need not be a permutation. -/
theorem map_wordMap_of_corner {π : Fin 3 → Fin 3} (hσ : ∀ i, σ (corner i) = corner (π i))
    (w : List (Fin 3)) (x : Plane) :
    σ (sierpinskiIFS.wordMap w x) = sierpinskiIFS.wordMap (w.map π) (σ x) :=
  sierpinskiIFS.semiconj_wordMap (semiconj_sierpinskiIFS_of_corner hσ) w x

variable {π : Equiv.Perm (Fin 3)}

/-- An affine map permuting the corners maps the set of vertices of level `m` onto itself. -/
theorem image_vertices_of_corner (hσ : ∀ i, σ (corner i) = corner (π i)) (m : ℕ) :
    σ '' vertices m = vertices m := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨w, i, rfl⟩ := mem_vertices.1 hx
    rw [mem_preimage, map_wordMap_of_corner hσ, hσ]
    simpa using wordMap_corner_mem_vertices ((List.ofFn w).map π) (π i)
  · obtain ⟨w, i, rfl⟩ := mem_vertices.1 hx
    refine ⟨sierpinskiIFS.wordMap ((List.ofFn w).map π.symm) (corner (π.symm i)), ?_, ?_⟩
    · simpa using wordMap_corner_mem_vertices ((List.ofFn w).map π.symm) (π.symm i)
    · rw [map_wordMap_of_corner hσ, hσ, List.map_map, Equiv.self_comp_symm, List.map_id,
        Equiv.apply_symm_apply]

/-- An affine map permuting the corners maps the set of edges of level `m` onto itself. -/
theorem image_edges_of_corner (hσ : ∀ i, σ (corner i) = corner (π i)) (m : ℕ) :
    Sym2.map σ '' edges m = edges m := by
  refine Subset.antisymm (image_subset_iff.2 fun e he ↦ ?_) fun e he ↦ ?_
  · obtain ⟨w, i, rfl⟩ := mem_edges.1 he
    rw [mem_preimage, Sym2.map_mk, map_wordMap_of_corner hσ, map_wordMap_of_corner hσ, hσ, hσ]
    simpa using wordMap_corner_mem_neighbors ((List.ofFn w).map π)
      (π.injective.ne (by simp : i ≠ i + 1))
  · obtain ⟨w, i, rfl⟩ := mem_edges.1 he
    refine ⟨s(sierpinskiIFS.wordMap ((List.ofFn w).map π.symm) (corner (π.symm i)),
      sierpinskiIFS.wordMap ((List.ofFn w).map π.symm) (corner (π.symm (i + 1)))), ?_, ?_⟩
    · simpa using wordMap_corner_mem_neighbors ((List.ofFn w).map π.symm)
        (π.symm.injective.ne (by simp : i ≠ i + 1))
    · simp only [Sym2.map_mk, map_wordMap_of_corner hσ, hσ, List.map_map, Equiv.self_comp_symm,
        List.map_id, Equiv.apply_symm_apply]

/-- An affine map permuting the corners maps the set `V_*` of all vertices onto itself. -/
theorem image_vertexSet_of_corner (hσ : ∀ i, σ (corner i) = corner (π i)) :
    σ '' vertexSet = vertexSet := by
  have h : vertexSet = ⋃ m, (vertices m : Set Plane) := by
    ext x
    simp [mem_vertexSet]
  simp only [h, image_iUnion, image_vertices_of_corner hσ]

/-- An affine map permuting the corners maps the gasket onto itself. -/
theorem image_eq_of_isAttractor_of_corner {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    (hσ : ∀ i, σ (corner i) = corner (π i)) : σ '' K = K :=
  (hK.image σ.continuous_of_finiteDimensional.continuousOn π.surjective
    (semiconj_sierpinskiIFS_of_corner hσ)).unique hK

/-- **The reflections of the gasket.** The reflection in the perpendicular bisector of the side
joining two corners `pᵢ` and `pⱼ` exchanges them and fixes the third corner. For `i = j` the
bisector is the whole plane and the reflection is the identity. -/
@[simp]
theorem reflection_perpBisector_corner (i j k : Fin 3) :
    EuclideanGeometry.reflection (AffineSubspace.perpBisector (corner i) (corner j)) (corner k) =
      corner (Equiv.swap i j k) := by
  rcases eq_or_ne k i with rfl | hi
  · rw [Equiv.swap_apply_left, EuclideanGeometry.reflection_perpBisector_left]
  rcases eq_or_ne k j with rfl | hj
  · rw [Equiv.swap_apply_right, EuclideanGeometry.reflection_perpBisector_right]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj, EuclideanGeometry.reflection_eq_self_iff,
    AffineSubspace.mem_perpBisector_iff_dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, corner_apply_zero, corner_apply_one]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [div_pow] at hi hj ⊢ <;> norm_num

end TauCeti.SierpinskiGasket
