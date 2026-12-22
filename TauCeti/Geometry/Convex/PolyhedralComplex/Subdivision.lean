/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic
import TauCeti.Analysis.Normed.Affine.Generic

/-!
# Cells in subdivisions of finite polyhedral complexes

Each cell of the original complex is covered by cells of the subdivision of the same
affine span, including along the original cell's boundary. A wall of the subdivision
lies in at most one original wall. These properties let one compare crossings across a
change of complex.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/Subdivision.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Claude.
-/

public section

open Set Filter Topology

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {C D : FinitePolyhedralComplex h}

/-- If a convex set is covered by cells contained in it, it is covered by those with
the same affine span. -/
theorem exists_mem_cells_subset_affineSpan_eq_of_cover (C : FinitePolyhedralComplex h)
    {P : Set V} (hconv : Convex ℝ P)
    (hcover : ∀ x ∈ P, ∃ Q ∈ C.cells, Q ⊆ P ∧ x ∈ Q) {x : V} (hx : x ∈ P) :
    ∃ Q ∈ C.cells, Q ⊆ P ∧ x ∈ Q ∧ affineSpan ℝ Q = affineSpan ℝ P := by
  classical
  let := h.finiteDimensional
  let Good := {Q : C.cells // (Q : Set V) ⊆ P ∧ affineSpan ℝ (Q : Set V) = affineSpan ℝ P}
  let U : Set V := ⋃ Q : Good, (Q.val : Set V)
  have hU : IsClosed U := isClosed_iUnion_of_finite fun Q : Good =>
    (C.isConvexPolyhedron Q.val.property).isClosed
  -- Cells with smaller affine spans cannot cover a relative neighborhood.
  have hri : intrinsicInterior ℝ P ⊆ U := by
    intro y hy
    by_contra hyU
    obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.mp hy
    obtain ⟨W, hW, hWP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (preimage_coe_mem_nhds_subtype.mp (mem_interior_iff_mem_nhds.mp hz))
    let Bad := {Q : C.cells // (Q : Set V) ⊆ P ∧ affineSpan ℝ (Q : Set V) ≠ affineSpan ℝ P}
    obtain ⟨Q, hdir⟩ := (affineSpan ℝ P).exists_direction_le_of_forall_mem
      (fun Q : Bad => affineSpan ℝ (Q.val : Set V)) z.property
      (inter_mem hW (hU.isOpen_compl.mem_nhds hyU)) (fun w hw hw' => by
        obtain ⟨Q, hQ, hQP, hwQ⟩ := hcover w (hWP ⟨hw'.1, hw⟩)
        have hne : affineSpan ℝ Q ≠ affineSpan ℝ P := fun he =>
          hw'.2 (mem_iUnion.mpr ⟨⟨⟨Q, hQ⟩, hQP, he⟩, hwQ⟩)
        exact ⟨⟨⟨Q, hQ⟩, hQP, hne⟩, subset_affineSpan ℝ Q hwQ⟩)
    have hle := affineSpan_mono ℝ Q.property.1
    exact Q.property.2 (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (le_antisymm (AffineSubspace.direction_le hle) hdir)
      ((C.nonempty Q.val Q.val.property).mono (subset_affineSpan ℝ (Q.val : Set V))) hle)
  -- The union is closed, so coverage extends from the relative interior to the boundary.
  have hne : P.Nonempty := ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hne.intrinsicInterior hconv
  have hseg := (hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hz (subset_intrinsicClosure hx)).trans hri
  have hxU := closure_minimal hseg hU
    (segment_subset_closure_openSegment (right_mem_segment ℝ z x))
  obtain ⟨Q, hxQ⟩ := mem_iUnion.mp hxU
  exact ⟨Q.val, Q.val.property, Q.property.1, hxQ, Q.property.2⟩

/-- Each point of an original cell is in a subdividing cell with the same affine span. -/
theorem IsSubdivision.exists_mem_cells_subset_affineSpan_eq (hCD : C.IsSubdivision D)
    {P : Set V} (hP : P ∈ D.cells) {x : V} (hx : x ∈ P) :
    ∃ Q ∈ C.cells, Q ⊆ P ∧ x ∈ Q ∧ affineSpan ℝ Q = affineSpan ℝ P :=
  C.exists_mem_cells_subset_affineSpan_eq_of_cover (D.isConvexPolyhedron hP).convex
    (fun _ hx => hCD.exists_mem_cells_subset hP hx) hx

/-- Each cell of a fixed codimension is covered by subdividing cells of that codimension. -/
theorem IsSubdivision.exists_mem_cellsOfCodimension_subset (hCD : C.IsSubdivision D)
    {k : ℕ} {P : Set V} (hP : P ∈ D.cellsOfCodimension k) {x : V} (hx : x ∈ P) :
    ∃ Q ∈ C.cellsOfCodimension k, Q ⊆ P ∧ x ∈ Q := by
  obtain ⟨hP, hdim⟩ := mem_cellsOfCodimension.mp hP
  obtain ⟨Q, hQ, hQP, hxQ, hspan⟩ := hCD.exists_mem_cells_subset_affineSpan_eq hP hx
  exact ⟨Q, mem_cellsOfCodimension.mpr ⟨hQ, by rwa [hspan]⟩, hQP, hxQ⟩

/-- The directions of nested cells of the same codimension agree, even in different complexes. -/
theorem direction_eq_of_subset_of_mem_cellsOfCodimension
    {k : ℕ} {P Q : Set V} (hP : P ∈ C.cellsOfCodimension k) (hQ : Q ∈ D.cellsOfCodimension k)
    (hPQ : P ⊆ Q) :
    (affineSpan ℝ P).direction = (affineSpan ℝ Q).direction := by
  let := h.finiteDimensional
  have hPdim := (mem_cellsOfCodimension.mp hP).2
  have hQdim := (mem_cellsOfCodimension.mp hQ).2
  exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le (affineSpan_mono ℝ hPQ))
    (by omega)

/-- Two cells of the same codimension containing a common cell of that codimension coincide. -/
theorem eq_of_subset_of_mem_cellsOfCodimension
    {k : ℕ} {P Q R : Set V} (hP : P ∈ C.cellsOfCodimension k)
    (hQ : Q ∈ D.cellsOfCodimension k) (hR : R ∈ D.cellsOfCodimension k)
    (hPQ : P ⊆ Q) (hPR : P ⊆ R) : Q = R := by
  let := h.finiteDimensional
  have hP' := (mem_cellsOfCodimension.mp hP).1
  have hQ' := (mem_cellsOfCodimension.mp hQ).1
  have hR' := (mem_cellsOfCodimension.mp hR).1
  have hPQR := subset_inter hPQ hPR
  have hne := (C.nonempty P hP').mono hPQR
  have hQR := D.face_closed Q hQ' (Q ∩ R) ⟨hne, D.inter_face Q hQ' R hR' hne⟩
  have hdir := AffineSubspace.direction_le (affineSpan_mono ℝ hPQR)
  have hdim := Submodule.finrank_mono hdir
  have hPQ' := direction_eq_of_subset_of_mem_cellsOfCodimension hP hQ hPQ
  have hPR' := direction_eq_of_subset_of_mem_cellsOfCodimension hP hR hPR
  exact (D.eq_of_subset_of_finrank_direction_le hQR hQ' inter_subset_left
    (hPQ' ▸ hdim)).symm.trans
    (D.eq_of_subset_of_finrank_direction_le hQR hR' inter_subset_right (hPR' ▸ hdim))

/-- The wall of `D` containing a given wall, if there is one. -/
noncomputable def containingWall (D : FinitePolyhedralComplex h) {C : FinitePolyhedralComplex h}
    (Q : C.walls) :
    Option D.walls := by
  classical
  exact if hQ : ∃ P : D.walls, (Q : Set V) ⊆ P then some hQ.choose else none

/-- The containing-wall lookup returns precisely the wall containing the given wall. -/
@[simp]
theorem containingWall_eq_some {Q : C.walls} {P : D.walls} :
    D.containingWall Q = some P ↔ (Q : Set V) ⊆ P := by
  classical
  unfold containingWall
  split_ifs with hQ
  · rw [Option.some.injEq]
    exact ⟨fun h => h ▸ hQ.choose_spec, fun hQP => Subtype.ext
      (eq_of_subset_of_mem_cellsOfCodimension Q.property hQ.choose.property P.property
        hQ.choose_spec hQP)⟩
  · exact iff_of_false (by simp) (fun hQP => hQ ⟨P, hQP⟩)

/-- The lookup is empty exactly when no wall contains the given wall. -/
@[simp]
theorem containingWall_eq_none {Q : C.walls} :
    D.containingWall Q = none ↔ ∀ P : D.walls, ¬ (Q : Set V) ⊆ P := by
  classical
  simp [containingWall]

end TauCeti.FinitePolyhedralComplex
