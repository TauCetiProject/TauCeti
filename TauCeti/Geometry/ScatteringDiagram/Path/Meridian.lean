/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Skeleton
public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.Conormal
import TauCeti.LinearAlgebra.AffineSpace.Triangle.Basic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Small meridians of polyhedral complexes

At a relative interior point of a joint, a positively oriented triangular loop
can be chosen in any prescribed complementary plane and arbitrarily small ball.
Its boundary is an admissible polygonal path. Its filled triangle meets the
codimension-two skeleton only at the given point and meets only cells containing
the joint. These loops measure the local wall product around a joint.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/Meridian.lean` and
`Mei/Geometry/Convex/Polyhedron/Path/Meridian.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set

namespace Affine.Triangle

open TauCeti (WallComplement singularSupport)

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If the vertices avoid the walls and the only possible singular point in the filled
triangle is its centroid, the three ordered edges form an admissible loop. -/
theorem exists_admissible_boundary (s : Triangle ℝ V) {W : ι → Set V}
    (hvertex : ∀ j a, s.points j ∉ W a)
    (hsingular : convexHull ℝ (range s.points) ∩ singularSupport W ⊆ {s.centroid}) :
    ∃ (x y z : WallComplement W) (_ : x ⟶ y) (_ : y ⟶ z) (_ : z ⟶ x),
      x.val = s.points 0 ∧ y.val = s.points 1 ∧ z.val = s.points 2 := by
  let a (j : Fin 3) : WallComplement W := ⟨s.points j, hvertex j⟩
  have hedge (j k : Fin 3) : (a j).AdmissibleSegment (a k) := by
    have hconv := convex_segment (𝕜 := ℝ) (s.points j) (s.points k)
    refine hconv.admissibleSegment_of_disjoint_singularSupport
      (Set.disjoint_left.mpr ?_) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    intro x hx hxs
    have hsub : segment ℝ (s.points j) (s.points k) ⊆ convexHull ℝ (range s.points) :=
      segment_subset_convexHull (mem_range_self j) (mem_range_self k)
    have hcent := Set.mem_singleton_iff.mp (hsingular ⟨hsub hx, hxs⟩)
    have hpair : ({j, k} : Set (Fin 3)) ≠ univ := by
      intro he
      have hcard := ncard_insert_le j ({k} : Set (Fin 3))
      simp [he] at hcard
    have hspan : segment ℝ (s.points j) (s.points k) ⊆
        (affineSpan ℝ (s.points '' {j, k}) : Set V) :=
      (affineSpan ℝ _).convex.segment_subset
        (subset_affineSpan ℝ _ ⟨j, by simp, rfl⟩) (subset_affineSpan ℝ _ ⟨k, by simp, rfl⟩)
    subst x
    exact s.centroid_notMem_affineSpan_of_ne_univ hpair (hspan hx)
  exact ⟨a 0, a 1, a 2, ⟨hedge 0 1⟩, ⟨hedge 1 2⟩, ⟨hedge 2 0⟩, rfl, rfl, rfl⟩

end Affine.Triangle

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {C : FinitePolyhedralComplex h}

/-- The singular support of the wall family lies in the codimension-at-least-two skeleton. -/
theorem singularSupport_walls_subset_support_codimensionGE (C : FinitePolyhedralComplex h) :
    singularSupport (fun W : C.walls => (W : Set V)) ⊆ (C.codimensionGE 2).support := by
  intro x hx
  have lower {W F : Set V} (hW : W ∈ C.walls) (hF : F ∈ C.cells) (hFW : F ⊆ W)
      (hne : F ≠ W) : F ∈ (C.codimensionGE 2).cells := by
    obtain ⟨hWC, hd⟩ := mem_cellsOfCodimension.mp hW
    have hlt : Module.finrank ℝ (affineSpan ℝ F).direction <
        Module.finrank ℝ (affineSpan ℝ W).direction :=
      lt_of_not_ge (fun hle => hne (C.eq_of_subset_of_finrank_direction_le hF hWC hFW hle))
    exact mem_cells_codimensionGE.mpr ⟨hF, by omega⟩
  rcases mem_singularSupport.mp hx with ⟨W, hxW⟩ | ⟨W, U, hdir, hxW, hxU⟩
  · have hWC := (mem_cellsOfCodimension.mp W.property).1
    obtain ⟨F, hF, hxF, hne⟩ :=
      (C.isConvexPolyhedron hWC).exists_isExposed_ne_of_mem_intrinsicFrontier hxW
    have hFC := C.face_closed _ hWC F ⟨⟨x, hxF⟩, hF⟩
    exact subset_support (lower W.property hFC hF.subset hne) hxF
  · obtain ⟨hWC, hdW⟩ := mem_cellsOfCodimension.mp W.property
    obtain ⟨hUC, hdU⟩ := mem_cellsOfCodimension.mp U.property
    have hIC := C.inter_mem_cells hWC hUC ⟨x, hxW, hxU⟩
    have hne : (W : Set V) ∩ U ≠ W := by
      intro he
      have hWU :=
        C.eq_of_subset_of_finrank_direction_le hWC hUC (Set.inter_eq_left.mp he) (by omega)
      exact hdir (congrArg (fun S : Set V => (affineSpan ℝ S).direction) hWU)
    exact subset_support (lower W.property hIC inter_subset_left hne) ⟨hxW, hxU⟩

/-- The relative interior of a wall of a complex avoids singular support. -/
theorem notMem_singularSupport_of_mem_intrinsicInterior_wall (C : FinitePolyhedralComplex h)
    {P : C.walls} {p : V} (hp : p ∈ intrinsicInterior ℝ (P : Set V)) :
    p ∉ singularSupport (fun Q : C.walls => (Q : Set V)) := by
  intro hs
  obtain ⟨Q, hQ, hpQ⟩ := mem_support.mp (C.singularSupport_walls_subset_support_codimensionGE hs)
  have he := (C.eventually_eq_of_mem_cells_codimensionGE P.property hp).self_of_nhds Q
    (C.cells_codimensionGE_antitone (by decide : 1 ≤ 2) hQ) hpQ
  rw [he] at hQ
  have hdQ := (mem_cells_codimensionGE.mp hQ).2
  have hdP := (mem_cellsOfCodimension.mp P.property).2
  omega

/-- The oriented edge frame of an isolating meridian evaluates nontrivially under a conormal
orientation of its joint. -/
theorem IsJointMeridian.conormal_apply_ne_zero {J : C.joints} {a b c : V}
    (hs : C.IsJointMeridian J a b c) {o : Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ)}
    (ho : o.IsConormal (affineSpan ℝ (J : Set V)).direction) :
    o.someVector ![b - a, c - a] ≠ 0 := by
  let s : Affine.Triangle ℝ V := ⟨![a, b, c], hs.affineIndependent⟩
  have hspan : range s.points = {a, b, c} := by
    simpa only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] using Fin.range_fin_three s.points
  have hT : IsCompl (affineSpan ℝ (J : Set V)).direction (vectorSpan ℝ (range s.points)) := by
    rw [hspan]
    exact hs.transverse
  have he : (fun j : Fin 2 => s.points j.succ -ᵥ s.points 0) = ![b - a, c - a] := by
    ext j
    fin_cases j <;> simp [s, vsub_eq_sub, Fin.succ]
  rw [← he]
  exact s.conormal_apply_ne_zero hT (Module.Ray.isConormal_iff.mp ho) o.someVector_ne_zero

/-- For a prescribed conormal orientation, a joint has arbitrarily small positively oriented
isolating triangles with admissible boundary in any complementary plane. -/
theorem exists_positive_isolating_joint_loop (C : FinitePolyhedralComplex h) {J : Set V}
    (hJ : J ∈ C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J) {T : Submodule ℝ V}
    (hT : IsCompl (affineSpan ℝ J).direction T)
    (o : Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ)) (ho : o.IsConormal (affineSpan ℝ J).direction)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Affine.Triangle ℝ V)
      (x y z : WallComplement (fun W : C.walls => (W : Set V)))
      (_ : x ⟶ y) (_ : y ⟶ z) (_ : z ⟶ x),
      0 < o.someVector (fun j : Fin 2 => s.points j.succ - s.points 0) ∧
      s.centroid = p ∧ vectorSpan ℝ (range s.points) = T ∧
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε ∧
      convexHull ℝ (range s.points) ∩ (C.codimensionGE 2).support = {p} ∧
      C.IsJointMeridian ⟨J, hJ⟩ x.val y.val z.val ∧
      x.val = s.points 0 ∧ y.val = s.points 1 ∧ z.val = s.points 2 := by
  obtain ⟨s, hsp, hplane, hball, hskeleton, -, -, hcells, hvert⟩ :=
    C.exists_isolating_joint_triangle hJ hp hT hε
  have hT' : IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) := by
    rwa [hplane]
  have hne := s.conormal_apply_ne_zero hT'
    (Module.Ray.isConormal_iff.mp ho) o.someVector_ne_zero
  obtain ⟨e, hpos⟩ := s.exists_reindex_alternatingMap_apply_pos o.someVector hne
  let t : Affine.Triangle ℝ V := s.reindex e
  have hrange : range t.points = range s.points := s.reindex_range_points e
  have htp : t.centroid = s.centroid := s.centroid_reindex e
  have htvert (j : Fin 3) (W : C.walls) : t.points j ∉ (W : Set V) := by
    simpa only [t, Affine.Simplex.reindex_points, Function.comp_apply] using hvert (e.symm j) W
  have hsing : convexHull ℝ (range s.points) ∩ singularSupport (fun W : C.walls => (W : Set V)) ⊆
      {s.centroid} := by
    rw [hsp, ← hskeleton]
    exact inter_subset_inter_right _ C.singularSupport_walls_subset_support_codimensionGE
  obtain ⟨x, y, z, e, f, r, hx, hy, hz⟩ := t.exists_admissible_boundary htvert
    (by simpa only [hrange, htp] using hsing)
  have hpoints : range t.points = {x.val, y.val, z.val} := by
    rw [Fin.range_fin_three, hx, hy, hz]
  have hc : t.centroid = p := htp.trans hsp
  refine ⟨t, x, y, z, e, f, r, hpos, hc, ?_, ?_, ?_, ?_, hx, hy, hz⟩
  · rwa [hrange]
  · rwa [hrange]
  · rwa [hrange]
  · have hpTriangle : p ∈ intrinsicInterior ℝ (convexHull ℝ (range t.points)) :=
      hc ▸ t.independent.centroid_mem_intrinsicInterior_convexHull
    refine ⟨?_, ⟨p, hp, hpoints ▸ hpTriangle, ?_⟩, ?_⟩ <;> rw [← hpoints, hrange]
    · exact hT'
    · exact hskeleton
    · exact hcells

end TauCeti.FinitePolyhedralComplex
