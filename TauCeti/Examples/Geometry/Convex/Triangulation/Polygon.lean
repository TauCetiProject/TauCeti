/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Algebra.Module.ZLattice.Haar
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Geometry.Convex.Triangulation.NormalizedVolume
import TauCeti.Geometry.Convex.Triangulation.Polygon
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Examples: lattice triangulations of segments and polygons

If a lattice triangulation of a set of dimension at most two has every lattice point of the set as
a vertex, then all its faces have index `1`
(`Submodule.IsLatticeTriangulation.latticeIndex_eq_one_of_finrank_le_two`).

* The indices of the triangles of each lattice triangulation of the square `[0, 2]²` add up to `8`
  (`TauCeti.Examples.LatticePolygon.sum_latticeIndex_Icc`), so the triangulation has `8` triangles
  if its vertices are the nine lattice points of the square
  (`TauCeti.Examples.LatticePolygon.card_triangles_Icc`).
* The segment from `0` to `2` in `ℝ` has a regular lattice triangulation that misses the lattice
  point `1` and has a face of index different from `1`
  (`TauCeti.Examples.LatticePolygon.exists_isRegular_latticeIndex_ne_one_Icc`).

That the bound on the dimension is needed is shown by Reeve's tetrahedra, in
`TauCeti.Examples.Geometry.Convex.Triangulation.Reeve`.
-/

public section

open Geometry Submodule

namespace TauCeti.Examples.LatticePolygon

private theorem one_notMem_zmultiples_two : (1 : ℝ) ∉ AddSubgroup.zmultiples (2 : ℝ) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  rintro ⟨n, hn⟩
  have : n * 2 = 1 := by exact_mod_cast (zsmul_eq_mul (2 : ℝ) n).symm.trans hn
  omega

/-- A lattice triangulation that misses a lattice point need not be unimodular: the segment from
`0` to `2` in `ℝ` has a regular lattice triangulation with a face of index different from `1`. -/
theorem exists_isRegular_latticeIndex_ne_one_Icc : ∃ K : SimplicialComplex ℝ ℝ,
    (AddSubgroup.toIntSubmodule (Int.castAddHom ℝ).range).IsLatticeTriangulation K (Set.Icc 0 2) ∧
      K.IsRegular ∧ ∃ s ∈ K.faces,
        (AddSubgroup.toIntSubmodule (Int.castAddHom ℝ).range).latticeIndex s ≠ 1 := by
  obtain ⟨K, hfin, hvert, hspace, hreg⟩ :=
    (Set.toFinite ({0, 2} : Set ℝ)).exists_isRegular_vertices_eq ℝ
  rw [convexHull_pair, segment_eq_Icc zero_le_two] at hspace
  refine ⟨K, ⟨hfin, ?_, hspace⟩, hreg, ?_⟩
  · rw [hvert]
    rintro _ (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
  -- A face whose convex hull contains `1` contains both `0` and `2`.
  obtain ⟨s, hs, h1⟩ := SimplicialComplex.mem_space_iff.1
    (hspace.ge ⟨zero_le_one, one_le_two⟩ : (1 : ℝ) ∈ K.space)
  have hsub : ∀ y ∈ s, y = 0 ∨ y = 2 := fun y hy =>
    hvert.le (SimplicialComplex.mem_vertices_of_mem_faces hs hy)
  have h2s : (2 : ℝ) ∈ s := by
    obtain ⟨y, hy, hy0⟩ := (convexOn_id convex_univ).exists_ge_of_mem_convexHull
      (Set.subset_univ _) h1
    obtain rfl | rfl := hsub y hy
    · norm_num at hy0
    · exact hy
  have h0s : (0 : ℝ) ∈ s := by
    obtain ⟨y, hy, hy0⟩ := (concaveOn_id convex_univ).exists_le_of_mem_convexHull
      (Set.subset_univ _) h1
    obtain rfl | rfl := hsub y hy
    · exact hy
    · norm_num at hy0
  refine ⟨s, hs, latticeIndex_ne_one_of_mem_directionLattice_of_notMem _ _
    (H := AddSubgroup.zmultiples 2) (fun p hp q hq _ => ?_) (v := 1)
    ((mem_directionLattice _ _).2 ⟨⟨1, by simp⟩, ?_⟩) ?_⟩
  · refine sub_mem ?_ ?_
    · obtain rfl | rfl := hsub p hp <;> simp
    · obtain rfl | rfl := hsub q hq <;> simp
  · simpa using (vectorSpan ℝ (s : Set ℝ)).smul_mem (1 / 2) (vsub_mem_vectorSpan ℝ h2s h0s)
  · exact one_notMem_zmultiples_two

/-- The indices of the triangles of each lattice triangulation of the square `[0, 2]²` add up to
`8`, the normalized area of the square. -/
theorem sum_latticeIndex_Icc {K : SimplicialComplex ℝ (Fin 2 → ℝ)}
    (hK : (span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).IsLatticeTriangulation K (Set.Icc 0 2)) :
    ∑ s ∈ hK.finite_faces.toFinset with s.card = 3,
      (span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).latticeIndex s = 8 := by
  have h := hK.sum_latticeIndex_mul_covolume (Pi.basisFun ℝ (Fin 2)).addHaar
  rw [ZLattice.covolume_span_addHaar, Module.Basis.addHaar_basisFun, MeasureTheory.measureReal_def,
    Real.volume_Icc_pi_toReal zero_le_two, mul_one] at h
  simp only [Module.finrank_fin_fun] at h
  norm_num [Nat.factorial] at h
  exact_mod_cast h

/-- A lattice triangulation of the square `[0, 2]²` whose vertices are its nine lattice points has
`8` triangles. -/
theorem card_triangles_Icc {K : SimplicialComplex ℝ (Fin 2 → ℝ)}
    (hK : (span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).IsLatticeTriangulation K (Set.Icc 0 2))
    (hfull : Set.Icc 0 2 ∩ span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) ⊆ K.vertices) :
    {s ∈ hK.finite_faces.toFinset | s.card = 3}.card = 8 := by
  rw [← sum_latticeIndex_Icc hK, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun s hs ↦ (hK.latticeIndex_eq_one_of_finrank_le_two hfull ?_
    (hK.finite_faces.mem_toFinset.1 (Finset.mem_filter.1 hs).1)).symm
  exact (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le

end TauCeti.Examples.LatticePolygon
