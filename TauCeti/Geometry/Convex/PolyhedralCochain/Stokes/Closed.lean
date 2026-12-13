/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Stokes.Joint
import TauCeti.Geometry.Convex.PolyhedralCochain.Complex
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Conormal
import TauCeti.LinearAlgebra.AffineSpace.Triangle.Basic

/-!
# Closed wall cochains and small triangular tests

A wall cochain on a finite polyhedral complex is closed exactly when its signed edge
pairings vanish on all sufficiently small complementary triangles surrounding relative
interior points of joints. The radius may depend on the joint and its interior point,
but is uniform over the test triangles. No compactness or absence of lineality is required.

This criterion turns closedness of a residual wall cochain into local vanishing of its
circulation. It uses the local Stokes formula
`exists_ball_isTransverse_and_sum_incident_eq_sum_succAbove` and the joint decomposition
`coboundary_ofFinsupp_eq_sum_joints`. In the converse, isolating triangles detect each
joint coefficient separately.
-/

public section

open Set Module

namespace TauCeti.PolyhedralCochain

variable {N V R E : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}
  [Ring R] [AddCommGroup E] [Module R E]

/-- A closed wall cochain has zero signed edge pairing on every sufficiently small
complementary triangle at a joint whose vertices avoid the supported walls. -/
theorem exists_ball_sum_succAbove_intersectionPairing_eq_zero
    (C : FinitePolyhedralComplex h) (f : OrientedCell h 1 →₀ E)
    (hf : ∀ σ ∈ f.support, σ.carrier ∈ C.cells)
    (hclosed : coboundary (ofFinsupp (R := R) f) = 0)
    {J : Set V} (hJ : J ∈ C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J) :
    ∃ ε > 0, ∀ s : Affine.Triangle ℝ V, p ∈ s.interior →
      IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) →
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
      (∀ σ ∈ f.support, ∀ j, s.points j ∉ σ.carrier) →
      ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) •
        OrientedCell.intersectionPairing (R := R) (s.points ∘ m.succAbove) f = 0 := by
  obtain ⟨ε, hε, hstokes⟩ :=
    exists_ball_isTransverse_and_sum_incident_eq_sum_succAbove (R := R) C f hf hJ hp
  obtain ⟨r, hr, hpairing⟩ :=
    exists_ball_isTransverse_and_intersectionPairing_coboundaryPresentation_eq_sum_succAbove
      (R := R) C f hf hJ hp
  refine ⟨min ε r, lt_min hε hr, fun s hps hcomp hball hv => ?_⟩
  obtain ⟨ht, -, -⟩ := hstokes s hps hcomp
    (hball.trans (Metric.ball_subset_ball (min_le_left ε r))) hv
  obtain ⟨-, he⟩ := hpairing s hps hcomp
    (hball.trans (Metric.ball_subset_ball (min_le_right ε r))) hv
  have hz : ofFinsupp (R := R) (coboundaryPresentation (R := R) f) = ofFinsupp 0 := by
    rw [← coboundary_ofFinsupp, hclosed, map_zero]
  have hpair := intersectionPairing_eq_of_ofFinsupp_eq hz
    (fun τ hτ => (ht τ hτ).toIsWeaklyTransverse) (by simp)
  simpa only [he, map_zero] using hpair

/-- Choose a positively oriented local test whose incidence sum vanishes. This is the
single-joint step in detecting the coboundary from local circulation. -/
private theorem exists_triangle_sum_incident_eq_zero
    (C : FinitePolyhedralComplex h) (f : OrientedCell h 1 →₀ E)
    (hf : ∀ σ ∈ f.support, σ.carrier ∈ C.cells)
    {J : Set V} (hJ : J ∈ C.joints) (σ : OrientedCell h 2) (hσ : σ.carrier = J)
    {p : V} (hp : p ∈ intrinsicInterior ℝ J)
    (htest : ∃ ε > 0, ∀ s : Affine.Triangle ℝ V, p ∈ s.interior →
      IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) →
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
      (∀ τ ∈ f.support, ∀ j, s.points j ∉ τ.carrier) →
      ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) •
        OrientedCell.intersectionPairing (R := R) (s.points ∘ m.succAbove) f = 0) :
    ∃ s : Affine.Triangle ℝ V,
      0 < σ.orientation.someVector (fun a : Fin 2 => s.points a.succ - s.points 0) ∧
      (∑ τ_wall ∈ f.support, ∑ τ ∈ τ_wall.boundaryFacets with τ.carrier = J,
        (τ.orientation.evalSign (fun a : Fin 2 => s.points a.succ - s.points 0) : ℤ) •
          f τ_wall) = 0 := by
  obtain ⟨ε, hε, hzero⟩ := htest
  obtain ⟨r, hr, hlocal⟩ :=
    exists_ball_isTransverse_and_sum_incident_eq_sum_succAbove (R := R) C f hf hJ hp
  obtain ⟨U, hU⟩ := (affineSpan ℝ J).direction.exists_isCompl
  obtain ⟨s, hs, hspan, hball, -, -, -, -, hv⟩ :=
    C.exists_isolating_joint_triangle hJ hp hU (lt_min hε hr)
  have hcomp : IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) :=
    hspan ▸ hU
  have hn := s.conormal_apply_ne_zero hcomp
    (Module.Ray.isConormal_iff.mp (hσ ▸ σ.isConormal)) σ.orientation.someVector_ne_zero
  obtain ⟨e, he⟩ := s.exists_reindex_alternatingMap_apply_pos _ hn
  have hint : p ∈ (s.reindex e).interior := by
    rw [← hs, ← s.centroid_reindex e]
    exact (s.reindex e).centroid_mem_interior
  have hcomp' : IsCompl (affineSpan ℝ J).direction
      (vectorSpan ℝ (range (s.reindex e).points)) := by
    rwa [s.reindex_range_points e]
  have hball' : convexHull ℝ (range (s.reindex e).points) ⊆ Metric.ball p (min ε r) := by
    rwa [s.reindex_range_points e]
  have hv' (τ : OrientedCell h 1) (hτ : τ ∈ f.support) (j : Fin 3) :
      (s.reindex e).points j ∉ τ.carrier :=
    hv (e.symm j) ⟨τ.carrier,
      FinitePolyhedralComplex.mem_cellsOfCodimension.mpr ⟨hf τ hτ, τ.finrank_direction_add⟩⟩
  obtain ⟨-, -, hinc⟩ := hlocal (s.reindex e) hint hcomp'
    (hball'.trans (Metric.ball_subset_ball (min_le_right ε r))) hv'
  exact ⟨s.reindex e, he, hinc.trans (hzero _ hint hcomp'
    (hball'.trans (Metric.ball_subset_ball (min_le_left ε r))) hv')⟩

/-- A wall presentation on a finite complex is closed if and only if its signed edge
pairings vanish on all sufficiently small complementary triangles at every joint.
Only the vertices need to avoid the supported walls; edge transversality follows
from the local geometry. -/
theorem coboundary_ofFinsupp_eq_zero_iff_sum_succAbove_intersectionPairing_eq_zero
    (C : FinitePolyhedralComplex h) (f : OrientedCell h 1 →₀ E)
    (hf : ∀ σ ∈ f.support, σ.carrier ∈ C.cells) :
    coboundary (ofFinsupp (R := R) f) = 0 ↔
      ∀ (J : C.joints) (p : V), p ∈ intrinsicInterior ℝ (J : Set V) →
        ∃ ε > 0, ∀ s : Affine.Triangle ℝ V, p ∈ s.interior →
          IsCompl (affineSpan ℝ (J : Set V)).direction (vectorSpan ℝ (range s.points)) →
          convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
          (∀ σ ∈ f.support, ∀ j, s.points j ∉ σ.carrier) →
          ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) •
            OrientedCell.intersectionPairing (R := R) (s.points ∘ m.succAbove) f = 0 := by
  classical
  constructor
  · intro hc J p hp
    exact exists_ball_sum_succAbove_intersectionPairing_eq_zero C f hf hc J.property hp
  · intro htest
    let := h.finiteDimensional
    let := Fintype.ofFinite C.joints
    choose σ hσ using fun J : C.joints =>
      C.exists_orientedCell_of_mem_cellsOfCodimension J.property
    have hpoint (J : C.joints) : ∃ p, p ∈ intrinsicInterior ℝ (J : Set V) := by
      have hcell := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp J.property).1
      exact (C.nonempty J hcell).intrinsicInterior (C.isConvexPolyhedron hcell).convex
    choose p hp using hpoint
    choose s hpos hinc using fun J =>
      exists_triangle_sum_incident_eq_zero C f hf J.property (σ J) (hσ J) (hp J)
        (htest J (p J) (hp J))
    rw [coboundary_ofFinsupp_eq_sum_joints C f
      (fun τ hτ => FinitePolyhedralComplex.mem_cellsOfCodimension.mpr
        ⟨hf τ hτ, τ.finrank_direction_add⟩) σ hσ
      (fun J a => (s J).points a.succ - (s J).points 0) hpos]
    exact Finset.sum_eq_zero fun J _ => by rw [hinc J, map_zero]

end TauCeti.PolyhedralCochain
