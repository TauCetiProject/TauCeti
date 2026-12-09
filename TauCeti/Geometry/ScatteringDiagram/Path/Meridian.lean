/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Skeleton
public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.Conormal
import TauCeti.Analysis.Normed.Affine.Triangle
import Mathlib.Combinatorics.Quiver.Path.Vertices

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

open TauCeti (AdmissiblePLPath WallComplement singularSupport)

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If the vertices avoid the walls and the only possible singular point in the filled
triangle is its centroid, the three ordered edges form an admissible loop. -/
theorem exists_admissible_boundary (s : Triangle ℝ V) {W : ι → Set V}
    (hvertex : ∀ j a, s.points j ∉ W a)
    (hsingular : convexHull ℝ (range s.points) ∩ singularSupport W ⊆ {s.centroid}) :
    ∃ (x : WallComplement W) (γ : AdmissiblePLPath x x),
      γ.vertices.map WallComplement.val = [s.points 0, s.points 1, s.points 2, s.points 0] := by
  let a (j : Fin 3) : WallComplement W := ⟨s.points j, hvertex j⟩
  have hedge (j k : Fin 3) : (a j).AdmissibleSegment (a k) := by
    have hconv := convex_segment (𝕜 := ℝ) (s.points j) (s.points k)
    refine hconv.admissibleSegment_of_disjoint_singularSupport
      (Set.disjoint_left.mpr ?_) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    intro x hx hxs
    have hsub : segment ℝ (s.points j) (s.points k) ⊆ convexHull ℝ (range s.points) :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (mem_range_self j)) (subset_convexHull ℝ _ (mem_range_self k))
    have hcent := Set.mem_singleton_iff.mp (hsingular ⟨hsub hx, hxs⟩)
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, _, rfl⟩ := hx
    exact s.centroid_ne_lineMap j k t hcent.symm
  let e01 : a 0 ⟶ a 1 := ⟨hedge 0 1⟩
  let e12 : a 1 ⟶ a 2 := ⟨hedge 1 2⟩
  let e20 : a 2 ⟶ a 0 := ⟨hedge 2 0⟩
  exact ⟨a 0, ((Quiver.Path.nil.cons e01).cons e12).cons e20, rfl⟩

end Affine.Triangle

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}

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

/-- A complementary plane to a joint direction is transverse to every incident wall. -/
theorem not_le_wall_direction_of_isCompl (C : FinitePolyhedralComplex h) {J W : Set V}
    (hJW : J ⊆ W) (hW : W ∈ C.walls) {T : Submodule ℝ V}
    (hT : IsCompl (affineSpan ℝ J).direction T) :
    ¬ T ≤ (affineSpan ℝ W).direction := by
  let := h.finiteDimensional
  intro hTW
  have htop : (⊤ : Submodule ℝ V) ≤ (affineSpan ℝ W).direction :=
    hT.sup_eq_top ▸ sup_le (AffineSubspace.direction_le (affineSpan_mono ℝ hJW)) hTW
  have hd := (mem_cellsOfCodimension.mp hW).2
  rw [top_le_iff.mp htop, finrank_top] at hd
  omega

/-- In a complementary plane through an interior point of a joint, one can inscribe an
arbitrarily small triangle centered at that point, with no vertex on a wall. Its filled
support meets the skeleton only at the center, misses the joint's relative boundary and
every other joint, and meets only cells containing the joint. -/
theorem exists_isolating_joint_triangle (C : FinitePolyhedralComplex h) {J : Set V}
    (hJ : J ∈ C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J) {T : Submodule ℝ V}
    (hT : IsCompl (affineSpan ℝ J).direction T) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Affine.Triangle ℝ V, s.centroid = p ∧ vectorSpan ℝ (range s.points) = T ∧
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε ∧
      convexHull ℝ (range s.points) ∩ (C.codimensionGE 2).support = {p} ∧
      Disjoint (convexHull ℝ (range s.points)) (intrinsicFrontier ℝ J) ∧
      (∀ Q ∈ C.joints, Q ≠ J → Disjoint (convexHull ℝ (range s.points)) Q) ∧
      (∀ Q ∈ C.cells, (convexHull ℝ (range s.points) ∩ Q).Nonempty → J ⊆ Q) ∧
      ∀ j (W : C.walls), s.points j ∉ (W : Set V) := by
  classical
  let := h.finiteDimensional
  obtain ⟨r, hr, hsk, hfront, hother, hcells⟩ := C.exists_ball_inter_support_codimensionGE_eq hJ hp
  obtain ⟨hdim, hisol⟩ := C.finrank_eq_and_ball_inter_slice_inter_support_eq_singleton hJ
    (intrinsicInterior_subset hp) hr (hsk ▸ fun _ hx => subset_affineSpan ℝ _ hx.2) T hT
  let R := min r ε
  have hR : 0 < R := lt_min hr hε
  have hball : Metric.ball p R ⊆ Metric.ball p r := Metric.ball_subset_ball (min_le_left _ _)
  let A := {W : C.walls // (Metric.ball p R ∩ (W : Set V)).Nonempty}
  have hJW (W : A) : J ⊆ (W.val : Set V) :=
    hcells _ (mem_cellsOfCodimension.mp W.val.property).1
      (W.property.mono (inter_subset_inter_left _ hball))
  obtain ⟨s, hcenter, hfill, hav⟩ := Affine.Triangle.exists_small_in_slice T hdim.ge hR
    (fun W : A => affineSpan ℝ (W.val : Set V))
    (fun W => subset_affineSpan ℝ _ (hJW W (intrinsicInterior_subset hp)))
    (fun W => C.not_le_wall_direction_of_isCompl (hJW W) W.val.property hT)
  have hplane : vectorSpan ℝ (range s.points) = T := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← direction_affineSpan, ← AffineSubspace.direction_mk' p T]
      apply AffineSubspace.direction_le (affineSpan_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      exact (hfill (subset_convexHull ℝ _ (mem_range_self j))).2
    · rw [s.independent.finrank_vectorSpan (Fintype.card_fin 3), hdim]
  have hfillball : convexHull ℝ (range s.points) ⊆ Metric.ball p r := fun _ hx => hball (hfill hx).1
  refine ⟨s, hcenter, hplane, fun _ hx => Metric.ball_subset_ball (min_le_right _ _) (hfill hx).1,
    ?_, hfront.mono_left hfillball, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · exact fun _ hx => hisol ▸ ⟨⟨hfillball hx.1, (hfill hx.1).2⟩, hx.2⟩
    · have hphull : p ∈ convexHull ℝ (range s.points) := by
        rw [← hcenter, s.centroid_eq_affineCombination]
        exact affineCombination_mem_convexHull (by simp [Finset.centroidWeights_apply])
          (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)
      exact singleton_subset_iff.mpr ⟨hphull, subset_support
        (C.cellsOfCodimension_subset_cells_codimensionGE 2 hJ) (intrinsicInterior_subset hp)⟩
  · intro Q hQ hne
    exact (hother Q (C.cellsOfCodimension_subset_cells_codimensionGE 2 hQ) hne).mono_left hfillball
  · rintro Q hQ ⟨z, hz, hzQ⟩
    exact hcells Q hQ ⟨z, hfillball hz, hzQ⟩
  · intro j W hj
    have hjfill := hfill (subset_convexHull ℝ _ (mem_range_self j))
    exact hav j ⟨W, ⟨s.points j, hjfill.1, hj⟩⟩ (subset_affineSpan ℝ _ hj)

/-- For a prescribed conormal orientation, a joint has arbitrarily small positively oriented
isolating triangles with admissible boundary in any complementary plane. -/
theorem exists_positive_isolating_joint_loop (C : FinitePolyhedralComplex h) {J : Set V}
    (hJ : J ∈ C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J) {T : Submodule ℝ V}
    (hT : IsCompl (affineSpan ℝ J).direction T)
    (o : Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ)) (ho : o.IsConormal (affineSpan ℝ J).direction)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Affine.Triangle ℝ V)
      (x : WallComplement (fun W : C.walls => (W : Set V))) (γ : AdmissiblePLPath x x),
      0 < o.someVector (fun j : Fin 2 => s.points j.succ - s.points 0) ∧
      s.centroid = p ∧ vectorSpan ℝ (range s.points) = T ∧
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε ∧
      convexHull ℝ (range s.points) ∩ (C.codimensionGE 2).support = {p} ∧
      Disjoint (convexHull ℝ (range s.points)) (intrinsicFrontier ℝ J) ∧
      (∀ Q ∈ C.joints, Q ≠ J → Disjoint (convexHull ℝ (range s.points)) Q) ∧
      (∀ Q ∈ C.cells, (convexHull ℝ (range s.points) ∩ Q).Nonempty → J ⊆ Q) ∧
      γ.vertices.map WallComplement.val = [s.points 0, s.points 1, s.points 2, s.points 0] := by
  obtain ⟨s, hsp, hplane, hball, hskeleton, hfront, hother, hcells, hvert⟩ :=
    C.exists_isolating_joint_triangle hJ hp hT hε
  have hne := s.conormal_apply_ne_zero (hplane ▸ hT)
    (Module.Ray.isConormal_iff.mp ho) o.someVector_ne_zero
  have hsing : convexHull ℝ (range s.points) ∩ singularSupport (fun W : C.walls => (W : Set V)) ⊆
      {s.centroid} := by
    rw [hsp, ← hskeleton]
    exact inter_subset_inter_right _ C.singularSupport_walls_subset_support_codimensionGE
  by_cases hpos : 0 < o.someVector (fun j : Fin 2 => s.points j.succ - s.points 0)
  · obtain ⟨x, γ, hγ⟩ := s.exists_admissible_boundary hvert hsing
    exact ⟨s, x, γ, hpos, hsp, hplane, hball, hskeleton, hfront, hother, hcells, hγ⟩
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let t : Affine.Triangle ℝ V := s.reindex e
  have ht (j : Fin 3) : t.points j = s.points (e j) := by
    simp [t, e, Affine.Simplex.reindex_points]
  have hrange : range t.points = range s.points := s.reindex_range_points e
  have htp : t.centroid = s.centroid := s.centroid_reindex e
  have hedge : (fun j : Fin 2 => t.points j.succ - t.points 0) =
      (fun j : Fin 2 => s.points j.succ - s.points 0) ∘ Equiv.swap 0 1 := by
    funext j
    fin_cases j <;> simp [ht, e, Equiv.swap_apply_def]
  obtain ⟨x, γ, hγ⟩ := t.exists_admissible_boundary (fun j W => ht j ▸ hvert (e j) W)
    (by simpa only [hrange, htp] using hsing)
  refine ⟨t, x, γ, ?_, htp.trans hsp, ?_⟩
  · rw [hedge, o.someVector.map_swap _ (by decide : (0 : Fin 2) ≠ 1)]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hne)
  · rw [hrange]
    exact ⟨hplane, hball, hskeleton, hfront, hother, hcells, hγ⟩

end TauCeti.FinitePolyhedralComplex
