/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.WallCover
public import TauCeti.Geometry.ScatteringDiagram.Path.Complex
import TauCeti.Geometry.Convex.PolyhedralComplex.AmbientSubdivision
import TauCeti.Combinatorics.Quiver.Symmetric

/-!
# Ambient subdivisions of directed diagrams

At each cutoff, finitely many active supports admit a common ambient subdivision
in which each support is covered by codimension-one cells contained in it.
Admissible paths for the subdivision map to admissible paths for the active
supports with the same ambient vertices.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Adapted.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author Codex.
-/

public section

open Set

namespace TauCeti.DirectedDiagram

noncomputable section

universe u

variable {Γ : Type} {Λ R V : Type*} {L : Type u} {ι : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  (D : DirectedDiagram (d := d) h H ι)

private def wallPresentation (j : ι) : RationalAffinePolyhedron h :=
  (isRationalNormalPolyhedron_iff.mp (D.wall j).rational_support).choose

private theorem wallPresentation_carrier (j : ι) :
    (D.wallPresentation j).carrier = (D.wall j).support :=
  (isRationalNormalPolyhedron_iff.mp (D.wall j).rational_support).choose_spec

/-- Subdivide the ambient space by the defining inequalities of every active support. -/
def adaptedComplex (k : ℕ) : FinitePolyhedralComplex h :=
  FinitePolyhedralComplex.ambientSubdivision (fun j : D.active k => D.wallPresentation j)

/-- The adapted complex covers the ambient space. -/
@[simp]
theorem support_adaptedComplex (k : ℕ) : (D.adaptedComplex k).support = univ := by
  rw [adaptedComplex, FinitePolyhedralComplex.support_ambientSubdivision]

/-- Every point of an active support belongs to a wall cell contained in
that support, with the same affine span. -/
theorem exists_mem_adaptedComplex_walls_subset (k : ℕ) (j : D.active k) {x : V}
    (hx : x ∈ D.levelSupport k j) :
    ∃ Q : (D.adaptedComplex k).walls, x ∈ (Q : Set V) ∧ (Q : Set V) ⊆ D.levelSupport k j ∧
      affineSpan ℝ (Q : Set V) = affineSpan ℝ (D.levelSupport k j) := by
  have hc (z : V) (hz : z ∈ D.levelSupport k j) :
      ∃ Q ∈ (D.adaptedComplex k).cells, z ∈ Q ∧ Q ⊆ D.levelSupport k j := by
    unfold adaptedComplex
    simpa only [D.wallPresentation_carrier] using
      FinitePolyhedralComplex.exists_mem_cells_ambientSubdivision_subset
        (fun a : D.active k => D.wallPresentation a) j
        ((D.wallPresentation_carrier j).symm ▸ hz)
  obtain ⟨Q, hQ, hsub, hxQ, hspan⟩ := (D.adaptedComplex k)
    |>.exists_mem_cells_subset_affineSpan_eq_of_cover (D.wall j).rational_support hc hx
  have hQ' : Q ∈ (D.adaptedComplex k).walls :=
    FinitePolyhedralComplex.mem_cellsOfCodimension.mpr
      ⟨hQ, hspan.symm ▸ (D.wall j).finrank_direction_add_one⟩
  exact ⟨⟨Q, hQ'⟩, hxQ, hsub, hspan⟩

/-- Raising the cutoff refines the adapted subdivision, using the same presentation
for each surviving wall. -/
theorem adaptedComplex_isSubdivision {k l : ℕ} (hkl : k ≤ l) :
    (D.adaptedComplex l).IsSubdivision (D.adaptedComplex k) := by
  unfold adaptedComplex
  exact FinitePolyhedralComplex.ambientSubdivision_isSubdivision_comp
    (fun j : D.active l => D.wallPresentation j) (Set.inclusion (D.active_mono hkl))

/-- An adapted complex covers the ambient space and subdivides each active support
into wall cells. Additional cuts are allowed. -/
structure IsAdapted (k : ℕ) (C : FinitePolyhedralComplex h) : Prop where
  /-- The complex covers the whole ambient space. -/
  support_eq_univ : C.support = univ
  /-- Each active support is covered by codimension-one cells lying in it. -/
  wallCover : ∀ j : D.active k, ∀ x ∈ D.levelSupport k j,
    ∃ Q : C.walls, x ∈ (Q : Set V) ∧ (Q : Set V) ⊆ D.levelSupport k j ∧
      affineSpan ℝ (Q : Set V) = affineSpan ℝ (D.levelSupport k j)

/-- Cutting by the defining rows of the active supports gives an adapted complex. -/
theorem isAdapted_adaptedComplex (k : ℕ) : D.IsAdapted k (D.adaptedComplex k) :=
  ⟨D.support_adaptedComplex k, fun j _ hx => D.exists_mem_adaptedComplex_walls_subset k j hx⟩

namespace IsAdapted

variable {D} {k : ℕ} {C : FinitePolyhedralComplex h} (A : D.IsAdapted k C)

/-- Forget the extra cuts of an adapted complex to read paths in the active diagram. -/
def pathPrefunctor : WallComplement (fun Q : C.walls => (Q : Set V)) ⥤q
    WallComplement (D.levelSupport k) :=
  WallComplement.wallCoverPrefunctor (fun j => (D.wall j).isConvexPolyhedron.isClosed) A.wallCover

/-- Forgetting the adapted cuts commutes with segment reversal. -/
instance : A.pathPrefunctor.MapReverse := by
  unfold pathPrefunctor
  infer_instance

/-- Forgetting the adapted cuts fixes all ambient points. -/
@[simp]
theorem pathPrefunctor_obj_val (x : WallComplement (fun Q : C.walls => (Q : Set V))) :
    (A.pathPrefunctor.obj x).val = x.val :=
  WallComplement.wallCoverPrefunctor_obj_val _ _ x

/-- Forgetting the adapted cuts fixes the ambient vertex list. -/
theorem vertices_pathPrefunctor {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) :
    (A.pathPrefunctor.mapPath p).vertices.map WallComplement.val =
      p.vertices.map WallComplement.val :=
  WallComplement.vertices_wallCoverPrefunctor _ _ p

/-- The chamber of an allowed point is the full cell containing it in its interior. -/
def chamber (x : WallComplement (fun Q : C.walls => (Q : Set V))) : C.cellsOfCodimension 0 :=
  let hc := (C.exists_unique_mem_interior_of_notMem_walls A.support_eq_univ
    (fun Q hQ => x.notMem ⟨Q, hQ⟩)).exists
  ⟨hc.choose, hc.choose_spec.1⟩

/-- An allowed point lies in the ordinary interior of its chamber. -/
theorem mem_interior_chamber (x : WallComplement (fun Q : C.walls => (Q : Set V))) :
    x.val ∈ interior (A.chamber x : Set V) := by
  unfold chamber
  exact (C.exists_unique_mem_interior_of_notMem_walls A.support_eq_univ
    (fun Q hQ => x.notMem ⟨Q, hQ⟩)).exists.choose_spec.2

/-- Any full cell whose interior contains the vertex is its chamber. -/
theorem chamber_eq_of_mem_interior (x : WallComplement (fun Q : C.walls => (Q : Set V)))
    (P : C.cellsOfCodimension 0) (hx : x.val ∈ interior (P : Set V)) :
    A.chamber x = P := by
  apply Subtype.ext
  exact C.eq_of_mem_intrinsicInterior
    (FinitePolyhedralComplex.mem_cellsOfCodimension.mp (A.chamber x).property).1
    (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1
    (interior_subset_intrinsicInterior (A.mem_interior_chamber x))
    (interior_subset_intrinsicInterior hx)

/-- The vertex made from an interior point has the original chamber. -/
@[simp]
theorem chamber_interiorVertex (P : C.cellsOfCodimension 0) (x : interior (P : Set V)) :
    A.chamber (C.interiorVertex P x) = P :=
  A.chamber_eq_of_mem_interior _ P
    (by simpa only [FinitePolyhedralComplex.interiorVertex_val] using x.property)

/-- The wall product of a path on an adapted complex uses the active directed labels. -/
def pathProduct {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) :
    BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) :=
  D.levelPathProduct k (A.pathPrefunctor.mapPath p)

/-- Evaluate the product via the corresponding path in the active diagram. -/
theorem pathProduct_def {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) :
    A.pathProduct p = D.levelPathProduct k (A.pathPrefunctor.mapPath p) := (rfl)

/-- The empty path has identity product. -/
@[simp]
theorem pathProduct_nil (x : WallComplement (fun Q : C.walls => (Q : Set V))) :
    A.pathProduct (Quiver.Path.nil : AdmissiblePLPath x x) = 1 := by
  rw [pathProduct_def, Prefunctor.mapPath_nil]
  -- The tower object has the BCH identity by definition (`PositiveDegrees.bchTower_obj`).
  exact D.levelPathProduct_nil k _

/-- On a composed path the later product multiplies on the left. -/
@[simp]
theorem pathProduct_comp {x y z : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    A.pathProduct (p.comp q) = A.pathProduct q * A.pathProduct p := by
  simp only [pathProduct_def, Prefunctor.mapPath_comp, D.levelPathProduct_comp]
  -- Tower multiplication is definitionally BCH multiplication (`PositiveDegrees.bchTower_obj`).
  rfl

/-- Reversing the path inverts its order-`k` product. -/
@[simp]
theorem pathProduct_reverse {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) : A.pathProduct p.reverse = (A.pathProduct p)⁻¹ := by
  simp only [pathProduct_def, Prefunctor.mapPath_reverse, D.levelPathProduct_reverse]
  -- Inversion in the tower object is BCH inversion (`PositiveDegrees.bchTower_obj`).
  rfl

/-- Any two points in one chamber are joined by a single segment with identity product. -/
theorem exists_segment_pathProduct_eq_one_of_chamber_eq
    {x y : WallComplement (fun Q : C.walls => (Q : Set V))} (hxy : A.chamber x = A.chamber y) :
    ∃ e : x ⟶ y, A.pathProduct e.toPath = 1 := by
  let P := A.chamber x
  have hx := A.mem_interior_chamber x
  have hy : y.val ∈ interior (P : Set V) := by
    simpa only [P, hxy] using A.mem_interior_chamber y
  have hPC := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap x.val y.val t ∈ interior (P : Set V) :=
    (C.isConvexPolyhedron hPC).convex.interior.lineMap_mem hx hy ht
  have hf (Q : C.walls) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap x.val y.val t ∉ (Q : Set V) := by
    intro hQ
    exact (C.interiorVertex P ⟨_, hseg t ht⟩).notMem Q
      (by simpa only [FinitePolyhedralComplex.interiorVertex_val] using hQ)
  let e : x ⟶ y := ⟨WallComplement.AdmissibleSegment.of_crossings_eq_empty C.isClosed_wall
    (Set.eq_empty_iff_forall_notMem.mpr fun ⟨Q, t⟩ hQt => by
      obtain ⟨ht, hQ⟩ := (WallComplement.mem_crossings x y Q t).mp hQt
      exact hf Q t ht hQ)⟩
  have he : WallComplement.crossings (A.pathPrefunctor.obj x) (A.pathPrefunctor.obj y) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨j, t⟩ hj => ?_
    obtain ⟨ht, hj⟩ := (WallComplement.mem_crossings _ _ j t).mp hj
    obtain ⟨Q, hQ, _, _⟩ := A.wallCover j _ hj
    exact hf Q t ht (by simpa only [pathPrefunctor_obj_val] using hQ)
  refine ⟨e, ?_⟩
  rw [pathProduct_def, Prefunctor.mapPath_toPath, levelPathProduct_def,
    Quiver.Path.wallPathProduct_toPath]
  exact WallComplement.segmentPathProduct_eq_one_of_crossings_eq_empty _ _ _ _ he

/-- If the diagram is consistent at a lower cutoff, projection to that cutoff
gives the same product for all adapted paths with common endpoints. -/
theorem truncationMap_pathProduct_eq {l : ℕ} (hlk : l ≤ k) (hl : D.IsLevelConsistent l)
    {x y : WallComplement (fun Q : C.walls => (Q : Set V))} (p q : AdmissiblePLPath x y) :
    BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hlk (A.pathProduct p) =
      BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hlk (A.pathProduct q) := by
  have hproj (r : AdmissiblePLPath x y) := D.truncationMap_levelPathProduct hlk
    (A.pathPrefunctor.mapPath r)
  -- At both cutoffs the tower objects are definitionally the corresponding BCH groups
  -- (`PositiveDegrees.bchTower_obj`), so the tower map acts as the BCH truncation map.
  simp only [PositiveDegrees.bchTower_map] at hproj
  exact (hproj p).trans ((hl.levelPathProduct_eq _ _).trans (hproj q).symm)

end IsAdapted

end

end TauCeti.DirectedDiagram
