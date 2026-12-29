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
import TauCeti.Geometry.Convex.NormalizedVolume
import TauCeti.Geometry.Convex.Triangulation.NormalizedVolume
import TauCeti.LinearAlgebra.Basis.IntSpan

/-!
# Examples: Reeve's tetrahedra

For a natural number `q`, consider the four points `(0, 0, 0)`, `(0, 0, 1)`, `(0, 1, 0)` and
`(q, 1, 1)`. For `q > 0` they are the vertices of Reeve's tetrahedron, and for `q = 0` the vertices
of a unit square. Their convex hull contains no other integer points, and for `q > 0` the index of
the tetrahedron is `q`. So an empty lattice simplex with four vertices can have any positive index,
while one with at most three points has index `1`
(`Submodule.latticeIndex_eq_one_of_card_le_three`).

For `q > 0` the tetrahedron is a face of each of its lattice triangulations. Hence for `q ≥ 2` it
has no unimodular triangulation, and the bound on the dimension in
`Submodule.IsLatticePolytope.exists_isRegular_latticeIndex_eq_one` is needed.

## References

* J. E. Reeve, *On the volume of lattice polyhedra*, Proc. London Math. Soc. (3) 7 (1957),
  378–395.
-/

public section

open Geometry Module Submodule

namespace TauCeti.Examples.Reeve

/-- The points `(0, 0, 0)`, `(0, 0, 1)`, `(0, 1, 0)` and `(q, 1, 1)`: the vertices of Reeve's
tetrahedron with parameter `q` for `q > 0`, and of a unit square for `q = 0`. -/
noncomputable def vertices (q : ℕ) : Finset (Fin 3 → ℝ) :=
  {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![(q : ℝ), 1, 1]}

/-- `vertices q` is the set of the points `(0, 0, 0)`, `(0, 0, 1)`, `(0, 1, 0)` and
`(q, 1, 1)`. -/
theorem vertices_def (q : ℕ) :
    vertices q = {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![(q : ℝ), 1, 1]} := (rfl)

/-- The elements of `vertices q` are `(0, 0, 0)`, `(0, 0, 1)`, `(0, 1, 0)` and `(q, 1, 1)`. -/
@[simp]
theorem mem_vertices_iff {q : ℕ} {x : Fin 3 → ℝ} : x ∈ vertices q ↔
    x = ![0, 0, 0] ∨ x = ![0, 0, 1] ∨ x = ![0, 1, 0] ∨ x = ![(q : ℝ), 1, 1] := by
  simp [vertices_def]

/-- There are four points in `vertices q`, also for `q = 0`. -/
@[simp]
theorem card_vertices (q : ℕ) : (vertices q).card = 4 := by
  simp [vertices_def, Finset.card_insert_of_notMem, funext_iff, Fin.forall_fin_succ]

private theorem forall_mem_vertices {q : ℕ} {p : (Fin 3 → ℝ) → Prop} : (∀ y ∈ vertices q, p y) ↔
    p ![0, 0, 0] ∧ p ![0, 0, 1] ∧ p ![0, 1, 0] ∧ p ![q, 1, 1] := by
  simp

/-- The points in `vertices q` are integer points. -/
theorem vertices_subset (q : ℕ) :
    (vertices q : Set (Fin 3 → ℝ)) ⊆ span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) := by
  rw [Pi.coe_span_int_basisFun]
  refine forall_mem_vertices.2 ⟨⟨![0, 0, 0], ?_⟩, ⟨![0, 0, 1], ?_⟩, ⟨![0, 1, 0], ?_⟩,
    ⟨![q, 1, 1], ?_⟩⟩ <;> simp [funext_iff, Fin.forall_fin_succ]

/-- **Reeve's tetrahedra are empty**: the only integer points in the convex hull of `vertices q` are
the points in `vertices q`. For `q = 0` the convex hull is a unit square. -/
theorem convexHull_vertices_inter (q : ℕ) :
    convexHull ℝ (vertices q : Set (Fin 3 → ℝ)) ∩ span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) =
      vertices q := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨subset_convexHull ℝ _ hx, vertices_subset q hx⟩
  rintro _ ⟨hx, hxL⟩
  rw [Pi.coe_span_int_basisFun] at hxL
  obtain ⟨n, rfl⟩ := hxL
  -- A linear inequality that holds at the vertices holds on their convex hull.
  have key (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (hf : ∀ y ∈ vertices q, f y ≤ c) :
      f ((Int.castAddHom ℝ).compLeft (Fin 3) n) ≤ c := by
    obtain ⟨y, hy, hxy⟩ := (f.convexOn convex_univ).exists_ge_of_mem_convexHull
      (Set.subset_univ _) hx
    exact hxy.trans (hf y hy)
  have h₁ := key (-.proj 1) 0 (by rw [forall_mem_vertices]; norm_num)
  have h₂ := key (-.proj 2) 0 (by rw [forall_mem_vertices]; norm_num)
  have h₃ := key (.proj 1) 1 (by rw [forall_mem_vertices]; norm_num)
  have h₄ := key (.proj 2) 1 (by rw [forall_mem_vertices]; norm_num)
  have h₅ := key (-.proj 0) 0 (by rw [forall_mem_vertices]; norm_num)
  have h₆ := key (.proj 0 - (q : ℝ) • .proj 1) 0 (by rw [forall_mem_vertices]; norm_num)
  have h₇ := key (.proj 0 - (q : ℝ) • .proj 2) 0 (by rw [forall_mem_vertices]; norm_num)
  have h₈ := key ((q : ℝ) • .proj 1 + (q : ℝ) • .proj 2 - .proj 0) q
    (by rw [forall_mem_vertices]; norm_num)
  simp only [LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom,
    smul_eq_mul] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  norm_cast at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have h : (n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∨ (n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 1) ∨
      (n 0 = 0 ∧ n 1 = 1 ∧ n 2 = 0) ∨ (n 0 = q ∧ n 1 = 1 ∧ n 2 = 1) := by
    obtain h1 | h1 : n 1 = 0 ∨ n 1 = 1 := by omega
    all_goals
      obtain h2 | h2 : n 2 = 0 ∨ n 2 = 1 := by omega
      all_goals
        rw [h1, h2] at h₈
        rw [h1] at h₆
        rw [h2] at h₇
        omega
  suffices (((n 0 : ℝ) = 0 ∧ (n 1 : ℝ) = 0 ∧ (n 2 : ℝ) = 0) ∨
      ((n 0 : ℝ) = 0 ∧ (n 1 : ℝ) = 0 ∧ (n 2 : ℝ) = 1) ∨
      ((n 0 : ℝ) = 0 ∧ (n 1 : ℝ) = 1 ∧ (n 2 : ℝ) = 0) ∨
      ((n 0 : ℝ) = q ∧ (n 1 : ℝ) = 1 ∧ (n 2 : ℝ) = 1)) by
    simpa [vertices_def, funext_iff, Fin.forall_fin_succ] using this
  exact_mod_cast h

/-- The points in `vertices q` other than the origin. -/
private noncomputable def edges (q : ℕ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, 1], ![0, 1, 0], ![(q : ℝ), 1, 1]]

private theorem vertices_eq_insert (q : ℕ) :
    vertices q = insert 0 (Finset.univ.image (edges q)) := by
  have h0 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by simp [funext_iff, Fin.forall_fin_succ]
  ext x
  simp [vertices_def, edges, h0, Fin.exists_fin_succ, eq_comm]

private theorem det_edges (q : ℕ) : (Pi.basisFun ℝ (Fin 3)).det (edges q) = -q := by
  rw [Pi.basisFun_det_apply, Matrix.det_fin_three]
  simp [edges]

private theorem linearIndependent_edges {q : ℕ} (hq : q ≠ 0) :
    LinearIndependent ℝ (edges q) := by
  refine ((Pi.basisFun ℝ (Fin 3)).is_basis_iff_det.2 ?_).1
  rw [det_edges]
  simpa using hq

/-- **The index of Reeve's tetrahedron** with parameter `q ≠ 0` is `q`. For `q = 0` the four points
are the vertices of a unit square. -/
theorem latticeIndex_vertices {q : ℕ} (hq : q ≠ 0) :
    (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).latticeIndex (vertices q) = q := by
  have h := (Pi.basisFun ℝ (Fin 3)).latticeIndex_insert_image_span_eq_abs_det (p := 0)
    (v := edges q) (fun i ↦ by
      rw [sub_zero]
      exact vertices_subset q (by rw [vertices_eq_insert]; simp))
    (by simpa using linearIndependent_edges hq)
  simp only [sub_zero] at h
  rw [det_edges, ← vertices_eq_insert, abs_neg, Nat.abs_cast] at h
  exact_mod_cast h

/-- For `q ≠ 0`, the vertices of Reeve's tetrahedron are affinely independent. -/
theorem affineIndependent_vertices {q : ℕ} (hq : q ≠ 0) :
    AffineIndependent ℝ ((↑) : vertices q → Fin 3 → ℝ) := by
  have hind := linearIndependent_edges hq
  have h := (linearIndependent_set_iff_affineIndependent_vadd_union_singleton ℝ
    (s := Set.range (edges q)) (by rintro _ ⟨i, rfl⟩; exact hind.ne_zero i) (0 : Fin 3 → ℝ)).1
      hind.linearIndepOn_id
  have hset : ({0} ∪ (fun v ↦ v +ᵥ (0 : Fin 3 → ℝ)) '' Set.range (edges q) : Set (Fin 3 → ℝ)) =
      vertices q := by
    simp [vertices_eq_insert]
  rwa [hset] at h

/-- For `q ≠ 0`, Reeve's tetrahedron is a face of each of its lattice triangulations. -/
theorem vertices_mem_faces {q : ℕ} (hq : q ≠ 0) {K : SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK : (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).IsLatticeTriangulation K
      (convexHull ℝ (vertices q : Set (Fin 3 → ℝ)))) :
    vertices q ∈ K.faces := by
  -- The normalized volume `q` of the tetrahedron is not zero, so `K` has a face with four vertices.
  have hdisj : ¬ ∀ s ∈ K.faces, s.card ≠ finrank ℝ (Fin 3 → ℝ) + 1 := by
    intro h
    have hsum := hK.sum_latticeIndex_mul_covolume MeasureTheory.volume
    have hq' := latticeIndex_mul_covolume _
      (fun x hx y hy ↦ sub_mem (vertices_subset q hx) (vertices_subset q hy))
      (affineIndependent_vertices hq) (by rw [card_vertices, finrank_fin_fun]) MeasureTheory.volume
    rw [Finset.filter_false_of_mem fun s hs ↦ h s (hK.finite_faces.mem_toFinset.1 hs),
      Finset.sum_empty, ← hq', latticeIndex_vertices hq] at hsum
    simp [hq, ZLattice.covolume_ne_zero] at hsum
  push Not at hdisj
  obtain ⟨s, hs, hs4⟩ := hdisj
  rw [finrank_fin_fun] at hs4
  -- Its vertices are integer points of the tetrahedron, so they are the four given points.
  have hsub : s ⊆ vertices q := fun x hx ↦ by
    rw [← Finset.mem_coe, ← convexHull_vertices_inter]
    exact ⟨hK.space_eq.le (K.subset_space hs hx),
      hK.vertices_subset (SimplicialComplex.mem_vertices_of_mem_faces hs hx)⟩
  rwa [← Finset.eq_of_subset_of_card_le hsub (by rw [card_vertices, hs4])]

/-- **Reeve's tetrahedra have no unimodular triangulation**: for `q ≥ 2`, each lattice triangulation
of the tetrahedron has a face of index different from `1`. -/
theorem exists_latticeIndex_ne_one {q : ℕ} (hq : 2 ≤ q) {K : SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK : (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).IsLatticeTriangulation K
      (convexHull ℝ (vertices q : Set (Fin 3 → ℝ)))) :
    ∃ s ∈ K.faces, (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).latticeIndex s ≠ 1 :=
  ⟨vertices q, vertices_mem_faces (by omega) hK, by rw [latticeIndex_vertices (by omega)]; omega⟩

end TauCeti.Examples.Reeve
