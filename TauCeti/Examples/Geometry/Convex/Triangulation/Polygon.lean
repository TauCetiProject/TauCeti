/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Examples.Geometry.Convex.LatticeIndex
import TauCeti.LinearAlgebra.Basis.IntSpan

/-!
# Examples: lattice triangulations that are not unimodular

If a lattice triangulation of a set of dimension at most two has every lattice point of the set as
a vertex, then all its faces have index `1`
(`Submodule.IsLatticeTriangulation.latticeIndex_eq_one_of_finrank_le_two`). Two examples show that
the hypotheses are needed.

* The segment from `0` to `2` in `ℝ` has a regular lattice triangulation that misses the lattice
  point `1` and has a face of index different from `1`
  (`TauCeti.Examples.LatticePolygon.exists_isRegular_latticeIndex_ne_one_Icc`).
* In dimension three, Reeve's tetrahedron has no lattice triangulation all of whose faces have
  index `1` (`TauCeti.Examples.LatticePolygon.exists_latticeIndex_ne_one_of_reeve`).

## References

* J. E. Reeve, *On the volume of lattice polyhedra*, Proc. London Math. Soc. (3) 7 (1957),
  378–395.
-/

public section

open Geometry Submodule

namespace TauCeti.Examples.LatticePolygon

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
  have hs02 : s = {0, 2} := Finset.Subset.antisymm (fun y hy => by simpa using hsub y hy)
    (Finset.insert_subset_iff.2 ⟨h0s, Finset.singleton_subset_iff.2 h2s⟩)
  refine ⟨s, hs, ?_⟩
  rw [hs02, latticeIndex_pair _ Toric.isIntegralLattice_castAddHom
    (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm (v := 1)
    (isPrimitive_def.2 ⟨LinearMap.id, by simp⟩) two_ne_zero (by simp)]
  norm_num

/-- The vertices of Reeve's tetrahedron of index `2`. -/
private noncomputable def reeveVertices : Finset (Fin 3 → ℝ) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]}

private theorem forall_mem_reeveVertices {p : (Fin 3 → ℝ) → Prop} : (∀ y ∈ reeveVertices, p y) ↔
    p ![0, 0, 0] ∧ p ![1, 0, 0] ∧ p ![0, 1, 0] ∧ p ![1, 1, 2] := by
  simp [reeveVertices]

/-- The only integer points of Reeve's tetrahedron are its vertices. -/
private theorem convexHull_reeveVertices_inter_subset :
    convexHull ℝ (reeveVertices : Set (Fin 3 → ℝ)) ∩ span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) ⊆
      reeveVertices := by
  rintro _ ⟨hx, hxL⟩
  rw [Pi.coe_span_int_basisFun] at hxL
  obtain ⟨n, rfl⟩ := hxL
  -- The four facet inequalities of the tetrahedron.
  have key (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (hf : ∀ y ∈ reeveVertices, f y ≤ c) :
      f ((Int.castAddHom ℝ).compLeft (Fin 3) n) ≤ c := by
    obtain ⟨y, hy, hxy⟩ := (f.convexOn convex_univ).exists_ge_of_mem_convexHull
      (Set.subset_univ _) hx
    exact hxy.trans (hf y hy)
  have h₀ := key (-.proj 2) 0 (by rw [forall_mem_reeveVertices]; norm_num)
  have h₁ := key (.proj 2 - (2 : ℝ) • .proj 0) 0 (by rw [forall_mem_reeveVertices]; norm_num)
  have h₂ := key (.proj 2 - (2 : ℝ) • .proj 1) 0 (by rw [forall_mem_reeveVertices]; norm_num)
  have h₃ := key ((2 : ℝ) • .proj 0 + (2 : ℝ) • .proj 1 - .proj 2) 2
    (by rw [forall_mem_reeveVertices]; norm_num)
  simp only [LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom,
    smul_eq_mul] at h₀ h₁ h₂ h₃
  norm_cast at h₀ h₁ h₂ h₃
  have h : (n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∨ (n 0 = 1 ∧ n 1 = 0 ∧ n 2 = 0) ∨
      (n 0 = 0 ∧ n 1 = 1 ∧ n 2 = 0) ∨ (n 0 = 1 ∧ n 1 = 1 ∧ n 2 = 2) := by omega
  suffices (((n 0 : ℝ) = 0 ∧ (n 1 : ℝ) = 0 ∧ (n 2 : ℝ) = 0) ∨
      ((n 0 : ℝ) = 1 ∧ (n 1 : ℝ) = 0 ∧ (n 2 : ℝ) = 0) ∨
      ((n 0 : ℝ) = 0 ∧ (n 1 : ℝ) = 1 ∧ (n 2 : ℝ) = 0) ∨
      ((n 0 : ℝ) = 1 ∧ (n 1 : ℝ) = 1 ∧ (n 2 : ℝ) = 2)) by
    simpa [reeveVertices, funext_iff, Fin.forall_fin_succ] using this
  exact_mod_cast h

/-- A set of vertices of Reeve's tetrahedron whose convex hull contains the barycentre contains all
four vertices. -/
private theorem reeveVertices_subset_of_mem_convexHull {s : Finset (Fin 3 → ℝ)}
    (hsub : s ⊆ reeveVertices)
    (hs : ![1 / 2, 1 / 2, 1 / 2] ∈ convexHull ℝ (s : Set (Fin 3 → ℝ))) : reeveVertices ⊆ s := by
  have key (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (v : Fin 3 → ℝ) (hc : c < f ![1 / 2, 1 / 2, 1 / 2])
      (hf : ∀ y ∈ reeveVertices, c < f y → y = v) : v ∈ s := by
    obtain ⟨y, hy, hxy⟩ := (f.convexOn convex_univ).exists_ge_of_mem_convexHull
      (Set.subset_univ _) hs
    exact hf y (hsub hy) (hc.trans_le hxy) ▸ hy
  have h₀ : ![0, 0, 0] ∈ s := key (.proj 2 - (2 : ℝ) • .proj 0 - (2 : ℝ) • .proj 1) (-2) _
    (by norm_num) (by rw [forall_mem_reeveVertices]; norm_num)
  have h₁ : ![1, 0, 0] ∈ s := key ((2 : ℝ) • .proj 0 - .proj 2) 0 _
    (by norm_num) (by rw [forall_mem_reeveVertices]; norm_num)
  have h₂ : ![0, 1, 0] ∈ s := key ((2 : ℝ) • .proj 1 - .proj 2) 0 _
    (by norm_num) (by rw [forall_mem_reeveVertices]; norm_num)
  have h₃ : ![1, 1, 2] ∈ s := key (.proj 2) 0 _
    (by norm_num) (by rw [forall_mem_reeveVertices]; norm_num)
  exact forall_mem_reeveVertices.2 ⟨h₀, h₁, h₂, h₃⟩

/-- The bound on the dimension is needed: **Reeve's tetrahedron** in `ℝ³` has no lattice
triangulation all of whose faces have index `1`. -/
theorem exists_latticeIndex_ne_one_of_reeve {K : SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK : (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).IsLatticeTriangulation K
      (convexHull ℝ {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]})) :
    ∃ s ∈ K.faces, (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).latticeIndex s ≠ 1 := by
  have hR : ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]} : Set (Fin 3 → ℝ)) =
      reeveVertices := by simp [reeveVertices]
  obtain ⟨-, hvert, hspace⟩ := hK
  rw [hR] at hspace
  -- A face whose convex hull contains the barycentre contains all four vertices.
  have hbary : ![1 / 2, 1 / 2, 1 / 2] ∈ convexHull ℝ (reeveVertices : Set (Fin 3 → ℝ)) := by
    refine Finset.mem_convexHull'.2 ⟨fun _ => 1 / 4, by simp, ?_, ?_⟩ <;>
      norm_num [reeveVertices, funext_iff, Fin.forall_fin_succ, Finset.sum_insert]
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hspace.ge hbary)
  have hsub : s ⊆ reeveVertices := fun y hy =>
    convexHull_reeveVertices_inter_subset ⟨hspace.le (K.subset_space hs hy),
      hvert (SimplicialComplex.mem_vertices_of_mem_faces hs hy)⟩
  refine ⟨s, hs, ?_⟩
  rw [hsub.antisymm (reeveVertices_subset_of_mem_convexHull hsub hxs), reeveVertices,
    LatticeIndex.latticeIndex_tetrahedron]
  norm_num

end TauCeti.Examples.LatticePolygon
