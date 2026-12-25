/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Geometry.Convex.EmptyLatticeSimplex
import TauCeti.LinearAlgebra.Basis.IntSpan

/-!
# Unimodular triangulations of lattice polygons

Let `L : Submodule ℤ E` be a lattice in a real vector space `E`, and let `P` be a lattice polytope
of dimension at most two: a point, a segment or a polygon, in a space `E` of any dimension. A
lattice triangulation of `P` whose vertices are all the lattice points of `P` is unimodular, that
is, each of its faces has index `1`. In particular `P` has a regular unimodular triangulation.

Two examples show that the hypotheses are needed. A triangulation that misses a lattice point need
not be unimodular, already for a segment. In dimension three, Reeve's tetrahedron has no
unimodular lattice triangulation.

## Main statements

* `Submodule.IsLatticeTriangulation.latticeIndex_eq_one_of_finrank_le_two`: if a lattice
  triangulation of a set of dimension at most two has every lattice point of the set as a vertex,
  then its faces have index `1`.
* `Submodule.IsLatticePolytope.exists_isRegular_latticeIndex_eq_one`: a lattice polytope of
  dimension at most two has a regular lattice triangulation whose vertices are exactly its lattice
  points and whose faces have index `1`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3,
  Proposition 1.1 and the remark before it.
* J. E. Reeve, *On the volume of lattice polyhedra*, Proc. London Math. Soc. (3) 7 (1957),
  378–395, for the tetrahedron.
-/

public section

open Geometry Module

namespace Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E} {P : Set E}

/-- **Full triangulations of lattice polygons are unimodular.** Let `K` be a lattice triangulation
of a set `P` of dimension at most two. If every lattice point of `P` is a vertex of `K`, then every
face of `K` has index `1`. The set `P` need not be convex. -/
theorem IsLatticeTriangulation.latticeIndex_eq_one_of_finrank_le_two
    {K : SimplicialComplex ℝ E} (hK : L.IsLatticeTriangulation K P) (hfull : P ∩ L ⊆ K.vertices)
    (hdim : finrank ℝ (vectorSpan ℝ P) ≤ 2) {s : Finset E} (hs : s ∈ K.faces) :
    L.latticeIndex s = 1 := by
  obtain ⟨hfin, hvert, rfl⟩ := hK
  -- The underlying space lies in the affine span of the finitely many vertices.
  have hspace : K.space ⊆ affineSpan ℝ K.vertices := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact affineSpan_mono ℝ (fun y hy => SimplicialComplex.mem_vertices_of_mem_faces ht hy)
      (convexHull_subset_affineSpan _ hxt)
  have := finite_vectorSpan_of_finite ℝ (SimplicialComplex.finite_vertices hfin)
  have : FiniteDimensional ℝ (vectorSpan ℝ K.space) := by
    refine Submodule.finiteDimensional_of_le (S₂ := vectorSpan ℝ K.vertices) ?_
    rw [← direction_affineSpan ℝ K.vertices, AffineSubspace.direction_eq_vectorSpan]
    exact vectorSpan_mono ℝ hspace
  -- Hence a face has at most three vertices, and it is empty because `K` is full.
  have hcard := SimplicialComplex.finrank_direction_affineSpan_add_one hs
  have hle : finrank ℝ (affineSpan ℝ (s : Set E)).direction ≤ finrank ℝ (vectorSpan ℝ K.space) := by
    rw [direction_affineSpan]
    exact Submodule.finrank_mono (vectorSpan_mono ℝ (K.subset_space hs))
  exact L.latticeIndex_eq_one_of_card_le_three (by omega)
    (K.convexHull_inter_eq_of_inter_subset_vertices hfull hs fun x hx =>
      hvert (SimplicialComplex.mem_vertices_of_mem_faces hs hx))

/-- **Unimodular triangulations of lattice polygons.** A lattice polytope of dimension at most two
has a regular lattice triangulation whose vertices are exactly its lattice points and all of whose
faces have index `1`. -/
theorem IsLatticePolytope.exists_isRegular_latticeIndex_eq_one [L.IsLattice ℝ]
    (hP : L.IsLatticePolytope ℝ P) (hdim : finrank ℝ (vectorSpan ℝ P) ≤ 2) :
    ∃ K : SimplicialComplex ℝ E, L.IsLatticeTriangulation K P ∧ K.IsRegular ∧
      K.vertices = P ∩ L ∧ ∀ s ∈ K.faces, L.latticeIndex s = 1 := by
  obtain ⟨K, hK, hreg, hvert⟩ := hP.exists_isRegular_vertices_eq
  exact ⟨K, hK, hreg, hvert, fun _ hs =>
    hK.latticeIndex_eq_one_of_finrank_le_two hvert.ge hdim hs⟩

section Examples

/-- A finite set does not have index `1` if the differences of its points lie in a subgroup `H`
that misses a vector of the direction lattice. -/
private theorem latticeIndex_ne_one {s : Finset E} (H : AddSubgroup E)
    (hH : ∀ p ∈ s, ∀ q ∈ s, p - q ∈ H) {v : E} (hv : v ∈ L.directionLattice s) (hvH : v ∉ H) :
    L.latticeIndex s ≠ 1 := fun h => by
  rw [latticeIndex_def, AddSubgroup.relIndex_eq_one] at h
  exact hvH ((L.edgeLattice_le_iff s).2 (fun p hp q hq _ => hH p hp q hq) (h hv))

private theorem one_notMem_zmultiples_two : (1 : ℝ) ∉ AddSubgroup.zmultiples (2 : ℝ) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  rintro ⟨n, hn⟩
  have : n * 2 = 1 := by exact_mod_cast (zsmul_eq_mul (2 : ℝ) n).symm.trans hn
  omega

/-- A lattice triangulation that misses a lattice point need not be unimodular: the segment from
`0` to `2` in `ℝ` has a regular lattice triangulation with a face of index different from `1`. -/
example : ∃ K : SimplicialComplex ℝ ℝ,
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
  refine ⟨s, hs, latticeIndex_ne_one (AddSubgroup.zmultiples 2) (fun p hp q hq => ?_) (v := 1)
    ((mem_directionLattice _ _).2 ⟨⟨1, by simp⟩, ?_⟩) ?_⟩
  · refine sub_mem ?_ ?_
    · obtain rfl | rfl := hsub p hp <;> simp
    · obtain rfl | rfl := hsub q hq <;> simp
  · simpa using (vectorSpan ℝ (s : Set ℝ)).smul_mem (1 / 2) (vsub_mem_vectorSpan ℝ h2s h0s)
  · exact one_notMem_zmultiples_two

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
example {K : SimplicialComplex ℝ (Fin 3 → ℝ)}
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
  obtain ⟨h₀, h₁, h₂, h₃⟩ := forall_mem_reeveVertices.1 fun _ hy =>
    reeveVertices_subset_of_mem_convexHull hsub hxs hy
  -- The third coordinates of the vertices are even, but `(0, 0, 1)` is parallel to `s`.
  refine ⟨s, hs, latticeIndex_ne_one
    ((AddSubgroup.zmultiples (2 : ℝ)).comap (Pi.evalAddMonoidHom _ 2))
    (fun p hp q hq => ?_) (v := ![0, 0, 1]) ((mem_directionLattice _ _).2 ⟨?_, ?_⟩) ?_⟩
  · have h : ∀ y ∈ reeveVertices, y 2 ∈ AddSubgroup.zmultiples (2 : ℝ) := by
      rw [forall_mem_reeveVertices]; simp
    exact sub_mem (h p (hsub hp)) (h q (hsub hq))
  · rw [← SetLike.mem_coe, Pi.coe_span_int_basisFun]
    exact ⟨![0, 0, 1], by simp [funext_iff, Fin.forall_fin_succ]⟩
  · convert (vectorSpan ℝ (s : Set (Fin 3 → ℝ))).smul_mem (1 / 2)
      (sub_mem (vsub_mem_vectorSpan ℝ h₃ h₁) (vsub_mem_vectorSpan ℝ h₂ h₀)) using 1
    norm_num [funext_iff, Fin.forall_fin_succ]
  · simpa using one_notMem_zmultiples_two

end Examples

end Submodule
