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
public import TauCeti.Geometry.ScatteringDiagram.Path.Complex
import TauCeti.Geometry.Convex.PolyhedralComplex.Subdivision
import TauCeti.Combinatorics.Quiver.Symmetric
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.ScatteringDiagram.WallSubcomplex

/-!
# Ambient complexes adapted to directed diagrams

The active supports at each cutoff are unions of wall cells of one finite complex
covering the ambient space. Membership in an active support is constant on each
cell's relative interior. Increasing the cutoff subdivides the earlier complex.
Admissible paths in the adapted complex can be read in the indexed wall family.
Short transverse segments centered in the relative interior of a wall cell cross exactly
the active supports containing that cell. The construction gives small positively oriented
isolating joint meridians for use in local transport arguments.
More generally, a complex adapted at a cutoff covers the ambient space and subdivides
each active support into wall cells; its allowed points lie in unique chambers, and its
admissible paths carry order-`k` wall products, which are unchanged by subdivision.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Adapted.lean`,
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/CellCrossing.lean`, and
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Meridian.lean` in
[Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors.
-/

public section

open Set Filter Topology

namespace TauCeti.DirectedDiagram

open FinitePolyhedralComplex WallComplement BCHGroup CompletedGroup

variable {Γ Λ R L V ι : Type*}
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

/-- A single family of presentations gives the defining rows of the adapted complex
at every cutoff. -/
theorem exists_wallPresentation_adaptedComplex :
    ∃ P : ι → RationalAffinePolyhedron h, (∀ j, (P j).carrier = (D.wall j).support) ∧
      ∀ k, D.adaptedComplex k = ambientSubdivision (fun j : D.active k => P j) :=
  ⟨D.wallPresentation, D.wallPresentation_carrier, fun _ => rfl⟩

/-- The adapted complex covers the whole ambient space. -/
@[simp]
theorem support_adaptedComplex (k : ℕ) : (D.adaptedComplex k).support = univ := by
  simp [adaptedComplex]

/-- Each point of an active support belongs to an adapted wall contained in
that support and spanning the same hyperplane. -/
theorem exists_mem_adaptedComplex_walls_subset_affineSpan_eq (k : ℕ) (j : D.active k) {x : V}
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
theorem affineSpan_eq_of_mem_intrinsicInterior_adaptedComplex_walls {k : ℕ}
    {Q : Set V} (hQ : Q ∈ (D.adaptedComplex k).walls) {x : V}
    (hx : x ∈ intrinsicInterior ℝ Q) {j : D.active k} (hj : x ∈ D.levelSupport k j) :
    affineSpan ℝ Q = affineSpan ℝ (D.levelSupport k j) := by
  obtain ⟨P, hxP, -, hspan⟩ := D.exists_mem_adaptedComplex_walls_subset_affineSpan_eq k j hj
  have hsub := (D.adaptedComplex k).subset_of_mem_intrinsicInterior
    (mem_cellsOfCodimension.mp hQ).1 (mem_cellsOfCodimension.mp P.property).1 hx hxP
  rwa [eq_of_subset_of_mem_cellsOfCodimension hQ hQ P.property Subset.rfl hsub]

/-- The interior of an adapted wall, relative to its affine span, misses the
singular support of the active family. -/
theorem notMem_singularSupport_of_mem_intrinsicInterior_adaptedComplex_walls {k : ℕ}
    {Q : Set V} (hQ : Q ∈ (D.adaptedComplex k).walls) {x : V}
    (hx : x ∈ intrinsicInterior ℝ Q) : x ∉ singularSupport (D.levelSupport k) := by
  have hcover := singularSupport_subset_of_wall_cover
    (W := D.levelSupport k) (W' := fun Q : (D.adaptedComplex k).walls => (Q : Set V))
    (fun j => (D.wall j).isConvexPolyhedron.isClosed)
    (fun j _ hj => D.exists_mem_adaptedComplex_walls_subset_affineSpan_eq k j hj)
  exact fun hs => (D.adaptedComplex k).notMem_support_codimensionGE_of_mem_intrinsicInterior
    (by decide : 1 < 2) hQ hx
    ((D.adaptedComplex k).singularSupport_walls_subset_support_codimensionGE (hcover hs))

/-- A sufficiently short segment centered in an adapted wall's relative interior
is admissible in the active family when its direction is transverse to that wall.
It crosses exactly the supports containing the wall cell, all at the midpoint. -/
theorem eventually_exists_crossings_midpoint_of_mem_intrinsicInterior_adaptedComplex_walls
    {k : ℕ} {Q : Set V}
    (hQ : Q ∈ (D.adaptedComplex k).walls) {x v : V} (hx : x ∈ intrinsicInterior ℝ Q)
    (hv : v ∉ (affineSpan ℝ Q).direction) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ (y z : WallComplement (D.levelSupport k)) (_ : y ⟶ z),
        y.val = x - a • v ∧ z.val = x + a • v ∧
          ∀ j t, (j, t) ∈ WallComplement.crossings y z ↔
            Q ⊆ D.levelSupport k j ∧ t = (1 / 2 : ℝ) := by
  let := h.finiteDimensional
  have hreg := D.notMem_singularSupport_of_mem_intrinsicInterior_adaptedComplex_walls hQ hx
  have htrans (j : D.active k) (hj : x ∈ D.levelSupport k j) :
      v ∉ (affineSpan ℝ (D.levelSupport k j)).direction :=
    D.affineSpan_eq_of_mem_intrinsicInterior_adaptedComplex_walls hQ hx hj ▸ hv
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
    (fun j _ hx => D.exists_mem_adaptedComplex_walls_subset_affineSpan_eq k j hx)

/-- The adapted path map is the wall-cover map given by same-span coverage of active supports. -/
theorem adaptedPathPrefunctor_def (k : ℕ) :
    D.adaptedPathPrefunctor k =
      WallComplement.wallCoverPrefunctor
        (fun j : D.active k => (D.wall j).isConvexPolyhedron.isClosed)
        (fun j _ hx => D.exists_mem_adaptedComplex_walls_subset_affineSpan_eq k j hx) := by
  rw [adaptedPathPrefunctor]

/-- The adapted path map preserves the ambient point of each vertex. -/
@[simp]
theorem adaptedPathPrefunctor_obj_val (k : ℕ)
    (x : WallComplement (fun Q : (D.adaptedComplex k).walls => (Q : Set V))) :
    ((D.adaptedPathPrefunctor k).obj x).val = x.val := by
  simp [adaptedPathPrefunctor]

instance (k : ℕ) : (D.adaptedPathPrefunctor k).MapReverse := by
  unfold adaptedPathPrefunctor
  infer_instance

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
  ⟨D.support_adaptedComplex k,
    fun j _ hx => D.exists_mem_adaptedComplex_walls_subset_affineSpan_eq k j hx⟩

namespace IsAdapted

variable {D} {k : ℕ} {C : FinitePolyhedralComplex h} (A : D.IsAdapted k C)

/-- Forget the extra cuts of an adapted complex to read paths in the active diagram.
The map reduces to the wall-cover prefunctor so its projection laws apply directly. -/
abbrev pathPrefunctor : WallComplement (fun Q : C.walls => (Q : Set V)) ⥤q
    WallComplement (D.levelSupport k) :=
  WallComplement.wallCoverPrefunctor (fun j => (D.wall j).isConvexPolyhedron.isClosed) A.wallCover

include A in
/-- A joint of any adapted complex has arbitrarily small positively oriented
triangular meridians admissible in the complex. Every active support met by the
filled triangle contains the joint. -/
theorem exists_positive_isolating_joint_loop {J : Set V}
    (hJ : J ∈ C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J)
    {T : Submodule ℝ V} (hT : IsCompl (affineSpan ℝ J).direction T)
    (o : Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ)) (ho : o.IsConormal (affineSpan ℝ J).direction)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Affine.Triangle ℝ V) (x : WallComplement (fun Q : C.walls => (Q : Set V)))
      (γ : AdmissiblePLPath x x),
      0 < o.someVector (fun j : Fin 2 => s.points j.succ - s.points 0) ∧
      s.centroid = p ∧ vectorSpan ℝ (range s.points) = T ∧
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε ∧
      convexHull ℝ (range s.points) ∩ (C.codimensionGE 2).support = {p} ∧
      Disjoint (convexHull ℝ (range s.points)) (intrinsicFrontier ℝ J) ∧
      (∀ Q ∈ C.joints, Q ≠ J → Disjoint (convexHull ℝ (range s.points)) Q) ∧
      (∀ j : D.active k, (convexHull ℝ (range s.points) ∩ D.levelSupport k j).Nonempty →
        J ⊆ D.levelSupport k j) ∧
      γ.vertices.map WallComplement.val = [s.points 0, s.points 1, s.points 2, s.points 0] := by
  obtain ⟨s, x, y, z, e, f, r, hpos, hcenter, hplane, hball, hskeleton, hmer, hpoints, hx, hy,
    hz⟩ := C.exists_positive_isolating_joint_triangle_with_admissible_boundary hJ hp hT o ho hε
  let γ := (e.toPath.cons f).cons r
  have hvert :
      γ.vertices.map WallComplement.val = [s.points 0, s.points 1, s.points 2, s.points 0] := by
    simp [γ, Quiver.Path.vertices_cons, Quiver.Path.vertices_toPath, hx, hy, hz]
  have hfront : Disjoint (convexHull ℝ (range s.points)) (intrinsicFrontier ℝ J) := by
    rw [hpoints]
    exact hmer.disjoint_intrinsicFrontier
  have hcells : ∀ Q ∈ C.cells, (convexHull ℝ (range s.points) ∩ Q).Nonempty → J ⊆ Q := by
    rw [hpoints]
    exact hmer.incident
  refine ⟨s, x, γ, hpos, hcenter, hplane, hball, hskeleton, hfront, ?_, ?_, hvert⟩
  · intro Q hQ hne
    rw [hpoints]
    exact hmer.disjoint_joint_of_ne (Q := ⟨Q, hQ⟩) (fun he => hne (congrArg Subtype.val he))
  · rintro j ⟨q, hqs, hqj⟩
    obtain ⟨Q, hqQ, hQj, -⟩ := A.wallCover j q hqj
    exact (hcells Q (mem_cellsOfCodimension.mp Q.property).1 ⟨q, hqs, hqQ⟩).trans hQj

/-- The chamber of an allowed point is the full cell containing it in its interior. -/
noncomputable def chamber (x : WallComplement (fun Q : C.walls => (Q : Set V))) :
    C.cellsOfCodimension 0 :=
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
  exact (C.exists_unique_mem_interior_of_notMem_walls A.support_eq_univ
    (fun Q hQ => x.notMem ⟨Q, hQ⟩)).unique
    ⟨(A.chamber x).property, A.mem_interior_chamber x⟩ ⟨P.property, hx⟩

/-- The vertex made from an interior point has the original chamber. -/
@[simp]
theorem chamber_interiorVertex (P : C.cellsOfCodimension 0) (x : interior (P : Set V)) :
    A.chamber (C.interiorVertex P x) = P :=
  A.chamber_eq_of_mem_interior _ P
    (by simpa only [FinitePolyhedralComplex.interiorVertex_val] using x.property)

/-- The wall product of a path on an adapted complex uses the active directed labels. -/
noncomputable def pathProduct {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) :
    BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) :=
  D.levelPathProduct k (A.pathPrefunctor.mapPath p)

/-- Evaluate the product via the corresponding path in the active diagram. -/
theorem pathProduct_def {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) :
    A.pathProduct p = D.levelPathProduct k (A.pathPrefunctor.mapPath p) := (rfl)

/-- Two positive single crossings of the same complex wall have the same path product. -/
theorem pathProduct_toPath_eq_of_positive_single_crossings_same_wall
    {Q : C.walls}
    {x y x' y' : WallComplement (fun W : C.walls => (W : Set V))}
    (e : x ⟶ y) (e' : x' ⟶ y') {t t' : ℝ}
    (ht : crossings x y = {(Q, t)}) (ht' : crossings x' y' = {(Q, t')})
    {ν : V →ₗ[ℝ] ℝ} (hν : (affineSpan ℝ (Q : Set V)).direction ≤ ν.ker)
    (hv : 0 < ν (y.val - x.val)) (hv' : 0 < ν (y'.val - x'.val)) :
    A.pathProduct e.toPath = A.pathProduct e'.toPath := by
  have hclosed (j : D.active k) : IsClosed (D.levelSupport k j) :=
    (D.wall j).isConvexPolyhedron.isClosed
  have htI := (mem_crossings x y Q t).mp (by simp [ht]) |>.1
  let xD := A.pathPrefunctor.obj x
  let yD := A.pathPrefunctor.obj y
  let p := AffineMap.lineMap xD.val yD.val t
  have hp : p ∉ singularSupport (D.levelSupport k) :=
    (A.pathPrefunctor.map e).down.regular t htI
  have hmem (j : D.active k) : p ∈ D.levelSupport k j ↔ (Q : Set V) ⊆ D.levelSupport k j := by
    have hc : (j, t) ∈ crossings xD yD ↔ p ∈ D.levelSupport k j := by
      simp only [p, mem_crossings, htI, true_and]
    exact hc.symm.trans (by
      simpa only [and_true] using
        mem_crossings_wallCoverPrefunctor_iff_of_singleton hclosed A.wallCover ht j t)
  let normal (j : D.active k) := h.realCharacter (D.wall j).normal
  let label (j : D.active k) := projection k (D.wall j).label
  have hproduct {a b : WallComplement (fun W : C.walls => (W : Set V))}
      (f : a ⟶ b) {s : ℝ} (hs : crossings a b = {(Q, s)}) :
      A.pathProduct f.toPath = germCrossingProduct normal label
        (D.commute_projection_of_affineSpan_eq k) p (b.val - a.val) hp := by
    rw [pathProduct_def, Prefunctor.mapPath_toPath, levelPathProduct_def,
      Quiver.Path.wallPathProduct_toPath]
    exact segmentPathProduct_eq_germCrossingProduct normal label _ hp (A.pathPrefunctor.map f)
      (a := 1) zero_lt_one (by simp) (fun j u =>
        (mem_crossings_wallCoverPrefunctor_iff_of_singleton hclosed A.wallCover hs j u).trans
          (and_congr (hmem j).symm Iff.rfl))
  rw [hproduct e ht, hproduct e' ht']
  apply germCrossingProduct_congr
  intro j hj
  have hνne : ν ≠ 0 := fun he => hv.ne' (by simp [he])
  have hker := Module.Dual.ker_eq_of_le_of_finrank_add_one ν hνne hν
    (mem_cellsOfCodimension.mp Q.property).2
  have hle : ν.ker ≤ (normal j).ker := by
    simp only [hker, normal, ← (D.wall j).direction_support]
    exact AffineSubspace.direction_le (affineSpan_mono ℝ ((hmem j).mp hj))
  obtain ⟨c, hcν⟩ :=
    Submodule.mem_span_singleton.mp (Module.Dual.mem_span_singleton_of_ker_le_ker hle)
  simp only [← hcν, LinearMap.smul_apply, smul_eq_mul]
  exact (mul_pos_iff_of_pos_right hv).trans (mul_pos_iff_of_pos_right hv').symm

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

/-- Subdividing an admissible path in an adapted complex preserves its path product. -/
theorem pathProduct_eq_of_isSubdivision
    {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    A.pathProduct q = A.pathProduct p := by
  rw [A.pathProduct_def, A.pathProduct_def, D.levelPathProduct_def, D.levelPathProduct_def,
    IsAdapted.pathPrefunctor, WallComplement.wallCoverPrefunctor_def]
  exact (hpq.map_coarsenPrefunctor _ _).wallPathProduct_eq
    (fun j : D.active k => h.realCharacter (D.wall j).normal)
    (fun j => CompletedGroup.projection k (D.wall j).label)
    (D.commute_projection_of_affineSpan_eq k)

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
  have hseg : segment ℝ x.val y.val ⊆ interior (P : Set V) :=
    (C.isConvexPolyhedron hPC).convex.interior.segment_subset hx hy
  have hf (Q : C.walls) {z : V} (hz : z ∈ segment ℝ x.val y.val) : z ∉ (Q : Set V) := by
    simpa only [FinitePolyhedralComplex.interiorVertex_val] using
      (C.interiorVertex P ⟨z, hseg hz⟩).notMem Q
  let e : x ⟶ y := ⟨WallComplement.AdmissibleSegment.of_crossings_eq_empty C.isClosed_wall
    (Set.eq_empty_iff_forall_notMem.mpr fun ⟨Q, t⟩ hQt => by
      obtain ⟨ht, hQ⟩ := (WallComplement.mem_crossings x y Q t).mp hQt
      exact hf Q (lineMap_mem_segment ℝ x.val y.val ht) hQ)⟩
  refine ⟨e, ?_⟩
  rw [pathProduct_def]
  -- The tower object is the bundled BCH group (`PositiveDegrees.bchTower_obj`),
  -- so its identity is definitionally the identity in the conclusion.
  change _ = (1 : (d.bchTower (fun n => (ℒ n).restrictScalars ℚ)).obj (Opposite.op k))
  rw [Prefunctor.mapPath_toPath, levelPathProduct_def,
    Quiver.Path.wallPathProduct_toPath]
  apply WallComplement.segmentPathProduct_eq_one_of_forall_notMem_of_ne_one
  intro z hz j _ hj
  obtain ⟨Q, hzQ, _, _⟩ := A.wallCover j z hj
  exact hf Q (by simpa only [WallComplement.wallCoverPrefunctor_obj_val] using hz) hzQ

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
  obtain ⟨s, x, γ, hpos, hcenter, hplane, hball, hskeleton, hfront, hother, hactive, hvert⟩ :=
    (D.isAdapted_adaptedComplex k).exists_positive_isolating_joint_loop hJ hp hT o ho hε
  refine ⟨s, (D.adaptedPathPrefunctor k).obj x, (D.adaptedPathPrefunctor k).mapPath γ,
    hpos, hcenter, hplane, hball, hskeleton, hfront, hother, hactive, ?_⟩
  rw [adaptedPathPrefunctor_def, Quiver.Path.vertices_map_val_wallCoverPrefunctor, hvert]

end TauCeti.DirectedDiagram
