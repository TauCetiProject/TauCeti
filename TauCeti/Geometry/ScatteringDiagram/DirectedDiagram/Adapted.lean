/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.AmbientSubdivision
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.WallCover
public import TauCeti.Geometry.ScatteringDiagram.Path.Meridian
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Germ

/-!
# Ambient complexes adapted to directed diagrams

The active supports at each cutoff are unions of wall cells of one finite complex
covering the ambient space. Membership in an active support is constant on each
cell's relative interior. Increasing the cutoff subdivides the earlier complex.
Admissible paths in the adapted complex can be read in the indexed wall family.
Short transverse segments through a wall cell cross exactly its incident supports.
Small positively oriented joint meridians compute local transport.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Adapted.lean` and
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Meridian.lean` in
[Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors.
-/

public section

open Set Filter Topology

namespace TauCeti.DirectedDiagram

open FinitePolyhedralComplex

variable {Γ : Type} {Λ R L V ι : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  (D : DirectedDiagram (d := d) h H ι)

private noncomputable def wallPresentation (j : ι) : RationalAffinePolyhedron h :=
  (isRationalNormalPolyhedron_iff.mp (D.wall j).rational_support).choose

private theorem wallPresentation_carrier (j : ι) :
    (D.wallPresentation j).carrier = (D.wall j).support :=
  (isRationalNormalPolyhedron_iff.mp (D.wall j).rational_support).choose_spec

/-- The ambient subdivision by the defining rows of the active supports. The
presentation of each indexed wall is fixed across all cutoffs. -/
noncomputable def adaptedComplex (k : ℕ) : FinitePolyhedralComplex h :=
  ambientSubdivision fun j : D.active k => D.wallPresentation j

/-- The adapted complex covers the whole ambient space. -/
@[simp]
theorem support_adaptedComplex (k : ℕ) : (D.adaptedComplex k).support = univ := by
  simp [adaptedComplex]

/-- Each point of an active support belongs to an adapted wall contained in
that support and spanning the same hyperplane. -/
theorem exists_mem_adaptedComplex_walls_subset (k : ℕ) (j : D.active k) {x : V}
    (hx : x ∈ D.levelSupport k j) :
    ∃ Q : (D.adaptedComplex k).walls, x ∈ (Q : Set V) ∧ (Q : Set V) ⊆ D.levelSupport k j ∧
      affineSpan ℝ (Q : Set V) = affineSpan ℝ (D.levelSupport k j) := by
  have hxP : x ∈ (D.wallPresentation j).carrier := by rwa [wallPresentation_carrier]
  obtain ⟨Q, hQ, hxQ, hsub, hspan⟩ :=
    exists_mem_cells_ambientSubdivision_subset_affineSpan_eq
      (fun a : D.active k => D.wallPresentation a) j hxP
  rw [wallPresentation_carrier] at hsub hspan
  have hdim := (D.wall j).finrank_direction_add_one
  exact ⟨⟨Q, mem_cellsOfCodimension.mpr ⟨hQ, by rwa [hspan]⟩⟩, hxQ, hsub, hspan⟩

/-- On the relative interior of an adapted cell, membership in an active
support is equivalent to containment of the whole closed cell. -/
theorem mem_levelSupport_iff_of_mem_intrinsicInterior_adaptedComplex (k : ℕ)
    {Q : Set V} (hQ : Q ∈ (D.adaptedComplex k).cells) {x : V}
    (hx : x ∈ intrinsicInterior ℝ Q) (j : D.active k) :
    x ∈ D.levelSupport k j ↔ Q ⊆ D.levelSupport k j := by
  simp only [levelSupport, ← D.wallPresentation_carrier j]
  exact ⟨subset_carrier_of_mem_intrinsicInterior_ambientSubdivision _ hQ j hx,
    fun hsub => hsub (intrinsicInterior_subset hx)⟩

/-- Every active support through a relative interior point of an adapted wall
has the wall's affine span. -/
theorem affineSpan_eq_of_mem_intrinsicInterior_adaptedWall {k : ℕ}
    {Q : Set V} (hQ : Q ∈ (D.adaptedComplex k).walls) {x : V}
    (hx : x ∈ intrinsicInterior ℝ Q) {j : D.active k} (hj : x ∈ D.levelSupport k j) :
    affineSpan ℝ Q = affineSpan ℝ (D.levelSupport k j) := by
  obtain ⟨P, hxP, -, hspan⟩ := D.exists_mem_adaptedComplex_walls_subset k j hj
  obtain ⟨hQc, hQdim⟩ := mem_cellsOfCodimension.mp hQ
  obtain ⟨hPc, hPdim⟩ := mem_cellsOfCodimension.mp P.property
  have hsub := (D.adaptedComplex k).subset_of_mem_intrinsicInterior hQc hPc hx hxP
  rw [(D.adaptedComplex k).eq_of_subset_of_finrank_direction_le hQc hPc hsub (by omega)]
  exact hspan

/-- The interior of an adapted wall, relative to its affine span, misses the
singular support of the active family. -/
theorem notMem_singularSupport_of_mem_intrinsicInterior_adaptedWall {k : ℕ}
    {Q : Set V} (hQ : Q ∈ (D.adaptedComplex k).walls) {x : V}
    (hx : x ∈ intrinsicInterior ℝ Q) : x ∉ singularSupport (D.levelSupport k) := by
  have haff {j : D.active k} (hj : x ∈ D.levelSupport k j) :=
    D.affineSpan_eq_of_mem_intrinsicInterior_adaptedWall hQ hx hj
  intro hs
  rcases mem_singularSupport.mp hs with ⟨j, hj⟩ | ⟨j, l, hne, hj, hl⟩
  · have hsupp := intrinsicFrontier_subset (D.wall j).isConvexPolyhedron.isClosed hj
    have hsub := (D.mem_levelSupport_iff_of_mem_intrinsicInterior_adaptedComplex k
      (mem_cellsOfCodimension.mp hQ).1 hx j).mp hsupp
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hj
    exact hj.2 (intrinsicInterior_mono_of_affineSpan_eq hsub (haff hsupp) hx)
  · exact hne (congrArg AffineSubspace.direction ((haff hj).symm.trans (haff hl)))

/-- A sufficiently short segment centered in an adapted wall's relative interior
is admissible in the active family when its direction is transverse to that wall.
It crosses exactly the supports containing the wall cell, all at the midpoint. -/
theorem eventually_exists_levelCrossings_midpoint {k : ℕ} {Q : Set V}
    (hQ : Q ∈ (D.adaptedComplex k).walls) {x v : V} (hx : x ∈ intrinsicInterior ℝ Q)
    (hv : v ∉ (affineSpan ℝ Q).direction) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ (y z : WallComplement (D.levelSupport k)) (_ : y ⟶ z),
        y.val = x - a • v ∧ z.val = x + a • v ∧
          ∀ j t, (j, t) ∈ WallComplement.crossings y z ↔
            Q ⊆ D.levelSupport k j ∧ t = (1 / 2 : ℝ) := by
  let := h.finiteDimensional
  have hreg := D.notMem_singularSupport_of_mem_intrinsicInterior_adaptedWall hQ hx
  have htrans (j : D.active k) (hj : x ∈ D.levelSupport k j) :
      v ∉ (affineSpan ℝ (D.levelSupport k j)).direction :=
    D.affineSpan_eq_of_mem_intrinsicInterior_adaptedWall hQ hx hj ▸ hv
  filter_upwards [WallComplement.eventually_exists_crossings_midpoint
    (fun j : D.active k => (D.wall j).isConvexPolyhedron.isClosed) hreg htrans] with a ha
  obtain ⟨y, z, e, hy, hz, hcross⟩ := ha
  refine ⟨y, z, e, hy, hz, fun j t => ?_⟩
  rw [hcross, D.mem_levelSupport_iff_of_mem_intrinsicInterior_adaptedComplex k
    (mem_cellsOfCodimension.mp hQ).1 hx j]

/-- Raising the cutoff subdivides the earlier adapted complex, including when
some support presentations have identical rows. -/
theorem adaptedComplex_isSubdivision {k l : ℕ} (hkl : k ≤ l) :
    (D.adaptedComplex l).IsSubdivision (D.adaptedComplex k) :=
  ambientSubdivision_isSubdivision_comp
    (fun j : D.active l => D.wallPresentation j) (Set.inclusion (D.active_mono hkl))

/-- Read an admissible path through the adapted complex in the original active
wall family, preserving the ambient vertex list. -/
noncomputable def adaptedPathPrefunctor (k : ℕ) :
    WallComplement (fun Q : (D.adaptedComplex k).walls => (Q : Set V)) ⥤q
      WallComplement (D.levelSupport k) :=
  WallComplement.wallCoverPrefunctor (fun j => (D.wall j).isConvexPolyhedron.isClosed)
    (fun j _ hx => D.exists_mem_adaptedComplex_walls_subset k j hx)

/-- The adapted path map preserves the ambient point of each vertex. -/
@[simp]
theorem adaptedPathPrefunctor_obj_val (k : ℕ)
    (x : WallComplement (fun Q : (D.adaptedComplex k).walls => (Q : Set V))) :
    ((D.adaptedPathPrefunctor k).obj x).val = x.val := by
  simp [adaptedPathPrefunctor]

instance (k : ℕ) : (D.adaptedPathPrefunctor k).MapReverse := by
  unfold adaptedPathPrefunctor
  infer_instance

/-- A joint of the adapted complex has arbitrarily small positively oriented
triangular meridians admissible for the active wall family. Every active support
met by the filled triangle contains the joint. -/
theorem exists_positive_isolating_level_joint_loop (k : ℕ) {J : Set V}
    (hJ : J ∈ (D.adaptedComplex k).joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J)
    {T : Submodule ℝ V} (hT : IsCompl (affineSpan ℝ J).direction T)
    (o : Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ)) (ho : o.IsConormal (affineSpan ℝ J).direction)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Affine.Triangle ℝ V) (x : WallComplement (D.levelSupport k))
      (γ : AdmissiblePLPath x x),
      0 < o.someVector (fun j : Fin 2 => s.points j.succ - s.points 0) ∧
      s.centroid = p ∧ vectorSpan ℝ (range s.points) = T ∧
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε ∧
      convexHull ℝ (range s.points) ∩ ((D.adaptedComplex k).codimensionGE 2).support = {p} ∧
      Disjoint (convexHull ℝ (range s.points)) (intrinsicFrontier ℝ J) ∧
      (∀ Q ∈ (D.adaptedComplex k).joints, Q ≠ J → Disjoint (convexHull ℝ (range s.points)) Q) ∧
      (∀ j : D.active k, (convexHull ℝ (range s.points) ∩ D.levelSupport k j).Nonempty →
        J ⊆ D.levelSupport k j) ∧
      γ.vertices.map WallComplement.val = [s.points 0, s.points 1, s.points 2, s.points 0] := by
  obtain ⟨s, x, γ, hpos, hcenter, hplane, hball, hskeleton, hfront, hother, hcells, hvert⟩ :=
    (D.adaptedComplex k).exists_positive_isolating_joint_loop hJ hp hT o ho hε
  refine ⟨s, (D.adaptedPathPrefunctor k).obj x, (D.adaptedPathPrefunctor k).mapPath γ,
    hpos, hcenter, hplane, hball, hskeleton, hfront, hother, ?_, ?_⟩
  · rintro j ⟨q, hqs, hqj⟩
    obtain ⟨Q, hqQ, hQj, -⟩ := D.exists_mem_adaptedComplex_walls_subset k j hqj
    exact (hcells Q (mem_cellsOfCodimension.mp Q.property).1 ⟨q, hqs, hqQ⟩).trans hQj
  · rw [← hvert, adaptedPathPrefunctor, WallComplement.vertices_wallCoverPrefunctor]

end TauCeti.DirectedDiagram
