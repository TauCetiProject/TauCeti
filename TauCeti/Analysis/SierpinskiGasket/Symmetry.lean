/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Projection
public import TauCeti.Analysis.SierpinskiGasket.Harmonic
import TauCeti.Analysis.SierpinskiGasket.Dirichlet

/-!
# Symmetries of the Sierpiński gasket

An affine map `σ` of the plane that permutes the three corners, `σ pᵢ = p_(π i)`, is a symmetry of
the gasket. It carries the cell map `Fᵢ` to `F_(π i)` (`map_cellMap_of_corner`), hence the map
`F_w` of a word `w` to that of the word `π w` (`map_wordMap_of_corner`). So it maps the vertex set
`V_m` of each level and every attractor onto themselves (`image_vertices_of_corner`,
`image_eq_of_isAttractor_of_corner`). Since the `(2/5, 2/5, 1/5)` rule treats the corners alike,
`f ∘ σ` is harmonic when `f` is (`IsHarmonic.comp_affineMap`). As a harmonic function on the gasket
is determined by its corner values, a symmetry of the corner values is a symmetry of the function
(`IsHarmonic.eqOn_comp_affineMap_iff`).

The reflection in the perpendicular bisector of the side joining `pᵢ` and `pⱼ` is such a map: it
exchanges `pᵢ` and `pⱼ` and fixes the third corner (`reflection_perpBisector_corner`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755.
-/

public section

open Set

namespace TauCeti.SierpinskiGasket

variable {σ : Plane →ᵃ[ℝ] Plane} {π : Equiv.Perm (Fin 3)}

/-- An affine map permuting the corners by `π` carries the cell map `Fᵢ` to `F_(π i)`. -/
theorem map_cellMap_of_corner (hσ : ∀ i, σ (corner i) = corner (π i)) (i : Fin 3) (x : Plane) :
    σ (cellMap i x) = cellMap (π i) (σ x) := by
  rw [cellMap_apply, cellMap_apply, σ.map_midpoint, hσ]

/-- An affine map permuting the corners by `π` carries the map `F_w` of a word to that of the word
`π w`. -/
theorem map_wordMap_of_corner (hσ : ∀ i, σ (corner i) = corner (π i)) (w : List (Fin 3))
    (x : Plane) :
    σ (sierpinskiIFS.wordMap w x) = sierpinskiIFS.wordMap (w.map π) (σ x) := by
  induction w with
  | nil => simp [IFS.wordMap_nil]
  | cons i w ih =>
    simp only [List.map_cons, IFS.wordMap_cons, Function.comp_apply, sierpinskiIFS_apply,
      map_cellMap_of_corner hσ, ih]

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

/-- An affine map permuting the corners maps the set `V_*` of all vertices onto itself. -/
theorem image_vertexSet_of_corner (hσ : ∀ i, σ (corner i) = corner (π i)) :
    σ '' vertexSet = vertexSet := by
  have h : vertexSet = ⋃ m, (vertices m : Set Plane) := by
    ext x
    simp [mem_vertexSet]
  simp only [h, image_iUnion, image_vertices_of_corner hσ]

/-- An affine map permuting the corners maps the gasket onto itself. -/
theorem image_eq_of_isAttractor_of_corner {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    (hσ : ∀ i, σ (corner i) = corner (π i)) : σ '' K = K := by
  have hV := image_vertexSet_of_corner hσ
  have hσc : Continuous σ := σ.continuous_of_finiteDimensional
  refine Subset.antisymm ?_ ?_
  · conv_lhs => rw [← closure_vertexSet hK]
    exact (image_closure_subset_closure_image hσc).trans (by rw [hV, closure_vertexSet hK])
  · conv_lhs => rw [← closure_vertexSet hK, ← hV]
    exact closure_minimal (image_mono (vertexSet_subset_of_isAttractor hK))
      (hK.isCompact.image hσc).isClosed

/-- **Harmonicity is invariant under the symmetries of the gasket.** If `f` is harmonic and `σ` is
an affine map permuting the corners, then `f ∘ σ` is harmonic. -/
theorem IsHarmonic.comp_affineMap {f : Plane → ℝ} (hf : IsHarmonic f)
    (hσ : ∀ i, σ (corner i) = corner (π i)) : IsHarmonic (f ∘ σ) := by
  rw [isHarmonic_iff_followsRule, followsRule_iff]
  intro w i
  -- The midpoint is a corner of the cell `F_(i+1)`; use the symmetric form of the rule there.
  have h := congrFun (((isHarmonic_iff_followsRule.1 hf).comp_wordMap
    (w.map π)).comp_cellMap_comp_corner (π (i + 1))) (π (i + 2))
  have hne : π (i + 2) ≠ π (i + 1) := π.injective.ne (by simp)
  rw [ruleMatrix_mulVec_apply, ite_eq_right hne, ← Equiv.sum_comp π] at h
  simp only [Function.comp_apply, cellMap_apply] at h
  simp only [Function.comp_apply, map_wordMap_of_corner hσ, σ.map_midpoint, hσ]
  rw [h, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

/-- **Symmetries of harmonic functions are symmetries of their corner values.** Let `f` and `g` be
harmonic and continuous on the gasket `K`, and let `σ` be an affine map permuting the corners by
`π`. Then `f ∘ σ = g` on `K` exactly when `f(p_(π i)) = g(pᵢ)` at every corner. -/
theorem IsHarmonic.eqOn_comp_affineMap_iff {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    {f g : Plane → ℝ} (hf : IsHarmonic f) (hg : IsHarmonic g) (hfK : ContinuousOn f K)
    (hgK : ContinuousOn g K) (hσ : ∀ i, σ (corner i) = corner (π i)) :
    EqOn (f ∘ σ) g K ↔ ∀ i, f (corner (π i)) = g (corner i) := by
  refine ⟨fun h i ↦ hσ i ▸ h (corner_mem_of_isAttractor hK i), fun h ↦ ?_⟩
  exact (hf.comp_affineMap hσ).eqOn_of_isAttractor hK hg
    (hfK.comp σ.continuous_of_finiteDimensional.continuousOn
      (mapsTo_iff_image_subset.2 (image_eq_of_isAttractor_of_corner hK hσ).subset)) hgK
    fun i ↦ by rw [Function.comp_apply, hσ, h]

/-- **The reflections of the gasket.** The reflection in the perpendicular bisector of the side
joining two corners `pᵢ` and `pⱼ` exchanges them and fixes the third corner. For `i = j` the
bisector is the whole plane and the reflection is the identity. -/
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
