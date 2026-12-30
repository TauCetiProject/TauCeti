/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Combinatorics.SetFamily.Quadrilateral
import TauCeti.Examples.Geometry.Convex.LatticeIndex
import TauCeti.LinearAlgebra.Basis.IntSpan

/-!
# Example: the square triangulated by its corners

The square `[0, 2]²` has a regular lattice triangulation whose only vertices are its four corners.
Each such triangulation has two triangles, and both have index `4`. So a lattice triangulation of a
polygon that misses lattice points of the polygon need not be unimodular. In contrast, if every
lattice point is a vertex, all indices are `1`
(`Submodule.IsLatticeTriangulation.latticeIndex_eq_one_of_finrank_le_two`).

## Main statements

* `TauCeti.Examples.LatticeSquare.exists_isRegular_vertices_eq_corners`: the triangulation exists.
* `TauCeti.Examples.LatticeSquare.ncard_triangles_eq_two`: a complex that covers the square and
  whose vertices are among the corners has two triangles.
* `TauCeti.Examples.LatticeSquare.latticeIndex_eq_four`: every triangle of a complex whose vertices
  are among the corners has index `4`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3.
-/

public section

open Geometry Submodule

namespace TauCeti.Examples.LatticeSquare

/-- The square `[0, 2]²` is the convex hull of its four corners. -/
private theorem convexHull_corners :
    convexHull ℝ {![0, 0], ![2, 0], ![2, 2], ![0, 2]} = Set.Icc (0 : Fin 2 → ℝ) 2 := by
  have h : ({![0, 0], ![2, 0], ![2, 2], ![0, 2]} : Set (Fin 2 → ℝ)) =
      Set.univ.pi fun _ ↦ {0, 2} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ_pi, Fin.forall_fin_two,
      funext_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [h, convexHull_pi, ← Set.pi_univ_Icc]
  simp [convexHull_pair, segment_eq_Icc]

/-- The square `[0, 2]²` has a regular lattice triangulation whose vertices are its four corners. -/
theorem exists_isRegular_vertices_eq_corners : ∃ K : SimplicialComplex ℝ (Fin 2 → ℝ),
    (span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).IsLatticeTriangulation K (Set.Icc 0 2) ∧
      K.IsRegular ∧ K.vertices = {![0, 0], ![2, 0], ![2, 2], ![0, 2]} := by
  obtain ⟨K, hfin, hvert, hspace, hreg⟩ := (Set.toFinite
    ({![0, 0], ![2, 0], ![2, 2], ![0, 2]} : Set (Fin 2 → ℝ))).exists_isRegular_vertices_eq ℝ
  refine ⟨K, ⟨hfin, ?_, hspace.trans convexHull_corners⟩, hreg, hvert⟩
  rw [hvert, Pi.coe_span_int_basisFun]
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [⟨![0, 0], by simp [funext_iff, Fin.forall_fin_two]⟩,
    ⟨![2, 0], by simp [funext_iff, Fin.forall_fin_two]⟩,
    ⟨![2, 2], by simp [funext_iff, Fin.forall_fin_two]⟩,
    ⟨![0, 2], by simp [funext_iff, Fin.forall_fin_two]⟩]

variable {K : SimplicialComplex ℝ (Fin 2 → ℝ)}

/-- Let `p` be a point of a face `s` of a complex whose vertices are among the corners of
`[0, 2]²`. If a linear function is larger than `r` at `p`, it is so at some corner in `s`. -/
private theorem exists_corner_mem (hK : K.vertices ⊆ {![0, 0], ![2, 0], ![2, 2], ![0, 2]})
    {s : Finset (Fin 2 → ℝ)} (hs : s ∈ K.faces) {p : Fin 2 → ℝ}
    (hp : p ∈ convexHull ℝ (s : Set (Fin 2 → ℝ))) (a b r : ℝ) (h : r < a * p 0 + b * p 1) :
    (r < 0 ∧ ![0, 0] ∈ s) ∨ (r < a * 2 ∧ ![2, 0] ∈ s) ∨ (r < a * 2 + b * 2 ∧ ![2, 2] ∈ s) ∨
      (r < b * 2 ∧ ![0, 2] ∈ s) := by
  obtain ⟨y, hy, hpy⟩ := ((a • LinearMap.proj 0 + b • LinearMap.proj 1 :
    (Fin 2 → ℝ) →ₗ[ℝ] ℝ).convexOn convex_univ).exists_ge_of_mem_convexHull (Set.subset_univ _) hp
  have hy' : r < a * y 0 + b * y 1 := h.trans_le (by simpa using hpy)
  obtain rfl | rfl | rfl | rfl := hK (SimplicialComplex.mem_vertices_of_mem_faces hs hy)
  · exact .inl ⟨by simpa using hy', hy⟩
  · exact .inr (.inl ⟨by simpa using hy', hy⟩)
  · exact .inr (.inr (.inl ⟨by simpa using hy', hy⟩))
  · exact .inr (.inr (.inr ⟨by simpa using hy', hy⟩))

/-- The two diagonals of the square `[0, 2]²` cross, so they are not both edges of a
simplicial complex. -/
private theorem diagonal_notMem_faces (h₁ : {![0, 0], ![2, 2]} ∈ K.faces) :
    {![2, 0], ![0, 2]} ∉ K.faces := fun h₂ ↦ by
  have hmem {p q : Fin 2 → ℝ} (hpq : p + q = ![2, 2]) :
      ![1, 1] ∈ convexHull ℝ (({p, q} : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) := by
    rw [Finset.coe_pair, convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← smul_add, hpq]
    norm_num [funext_iff, Fin.forall_fin_two]
  have hdisj : Disjoint ({![0, 0], ![2, 2]} : Set (Fin 2 → ℝ)) {![2, 0], ![0, 2]} := by simp
  simpa [hdisj.inter_eq] using
    K.inter_subset_convexHull h₁ h₂ ⟨hmem (by simp), hmem (by simp)⟩

/-- A simplicial complex whose vertices are among the corners of the square `[0, 2]²`, and which
covers the square, has two triangles. -/
theorem ncard_triangles_eq_two (hspace : Set.Icc 0 2 ⊆ K.space)
    (hK : K.vertices ⊆ {![0, 0], ![2, 0], ![2, 2], ![0, 2]}) :
    {s ∈ K.faces | s.card = 3}.ncard = 2 := by
  classical
  have hface {s t : Finset (Fin 2 → ℝ)} (hs : s ∈ K.faces) (hts : t ⊆ s) (ht : t.Nonempty) :
      t ∈ K.faces := K.down_closed hs hts ht
  refine Finset.ncard_eq_two_of_subset_powersetCard_three (a := ![0, 0]) (b := ![2, 0])
    (c := ![2, 2]) (d := ![0, 2]) (by simp)
    (fun s hs ↦ Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun x hx ↦ ?_, hs.2⟩)) ?_ ?_
    fun s ⟨hs, _⟩ t ⟨ht, _⟩ has hcs hbt hdt ↦ ?_
  · simpa using hK (SimplicialComplex.mem_vertices_of_mem_faces hs.1 hx)
  -- A face over `(1, 1 / 2)` contains the two lower corners and one of the upper corners.
  · have hp : ![1, 1 / 2] ∈ K.space := hspace (by
      norm_num [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two])
    obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
    have ha := exists_corner_mem hK hs hps (-1) (-1) (-2) (by norm_num)
    norm_num at ha
    have hb := exists_corner_mem hK hs hps 1 (-1) 0 (by norm_num)
    norm_num at hb
    have hcd := exists_corner_mem hK hs hps 0 1 0 (by norm_num)
    norm_num at hcd
    exact hcd.imp (fun h ↦ ⟨hface hs (by simp [Finset.insert_subset_iff, *]) (by simp), by simp⟩)
      fun h ↦ ⟨hface hs (by simp [Finset.insert_subset_iff, *]) (by simp), by simp⟩
  -- A face over `(1, 3 / 2)` contains the two upper corners and one of the lower corners.
  · have hp : ![1, 3 / 2] ∈ K.space := hspace (by
      norm_num [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two])
    obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
    have hc := exists_corner_mem hK hs hps 1 1 2 (by norm_num)
    norm_num at hc
    have hd := exists_corner_mem hK hs hps (-1) 1 0 (by norm_num)
    norm_num at hd
    have hab := exists_corner_mem hK hs hps 0 (-1) (-2) (by norm_num)
    norm_num at hab
    exact hab.imp (fun h ↦ ⟨hface hs (by simp [Finset.insert_subset_iff, *]) (by simp), by simp⟩)
      fun h ↦ ⟨hface hs (by simp [Finset.insert_subset_iff, *]) (by simp), by simp⟩
  · exact diagonal_notMem_faces (hface hs (by simp [Finset.insert_subset_iff, *]) (by simp))
      (hface ht (by simp [Finset.insert_subset_iff, *]) (by simp))

/-- In a simplicial complex whose vertices are among the corners of the square `[0, 2]²`, every
triangle has index `4`. The complex need not cover the square. -/
theorem latticeIndex_eq_four (hK : K.vertices ⊆ {![0, 0], ![2, 0], ![2, 2], ![0, 2]})
    {s : Finset (Fin 2 → ℝ)} (hs : s ∈ K.faces) (hcard : s.card = 3) :
    (span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).latticeIndex s = 4 :=
  LatticeIndex.latticeIndex_corners
    (fun _ hx ↦ hK (SimplicialComplex.mem_vertices_of_mem_faces hs hx)) hcard

end TauCeti.Examples.LatticeSquare
