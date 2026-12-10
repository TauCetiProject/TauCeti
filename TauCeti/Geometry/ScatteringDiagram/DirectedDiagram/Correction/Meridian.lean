/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Adapted
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction.Sweep

/-!
# Sweep corrections from positive meridians

In an ambient complex adapted to the active walls, choose a small positive triangle
at every joint. Its boundary defines the obstruction coefficient for that joint.
The resulting correction family uses the same conormal orientations for the triangles
and for the negative-ray sweeps. The radii can be prescribed independently at each joint.

This combines the isolating meridians and the joint sweep family from
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Boundary.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set TauCeti.FinitePolyhedralComplex

namespace TauCeti.DirectedDiagram.IsAdapted

universe u

variable {Γ : Type} {Λ R V ι : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [Module.Free ℤ Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  {D : DirectedDiagram (d := d) h H ι} {k : ℕ} {C : FinitePolyhedralComplex h}

/-- A finite adapted complex supplies a family of arbitrarily small positive triangular
meridians and the corresponding outgoing sweep corrections. The meridians are paths in
the complex, so they can be used to calculate the original joint logarithms by local
Stokes. Each triangle lies in the prescribed complementary direction and uses its
joint's chosen conormal orientation. -/
theorem exists_jointSweepCorrection
    (A : D.IsAdapted (k + 1) C) (hk : D.IsLevelConsistent k)
    (σ : C.joints → OrientedCell h 2) (hσ : ∀ j, (σ j).carrier = (j : Set V))
    (q : C.joints → V) (hq : ∀ j : C.joints, q j ∈ intrinsicInterior ℝ (j : Set V))
    (U : C.joints → Submodule ℝ V)
    (hU : ∀ j : C.joints, IsCompl (affineSpan ℝ (j : Set V)).direction (U j))
    (ε : C.joints → ℝ) (hε : ∀ j, 0 < ε j)
    (initial : Set ι)
    (hfull : ∀ j ∈ initial, ∃ b, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (hpure : ∀ j : D.active (k + 1), j.val ∉ initial → ∃ b ≤ k, (D.wall j).HasPureBirthLog b) :
    ∃ (s : C.joints → Affine.Triangle ℝ V)
      (x : C.joints → WallComplement (fun Q : C.walls => (Q : Set V)))
      (p : ∀ j, AdmissiblePLPath (x j) (x j)),
      (∀ j, 0 < (σ j).orientation.someVector (fun a : Fin 2 => (s j).points a.succ - (s j).points 0)
        ∧ (s j).centroid = q j ∧ vectorSpan ℝ (range (s j).points) = U j
        ∧ convexHull ℝ (range (s j).points) ⊆ Metric.ball (q j) (ε j)
        ∧ convexHull ℝ (range (s j).points) ∩ (C.codimensionGE 2).support = {q j}
        ∧ Disjoint (convexHull ℝ (range (s j).points)) (intrinsicFrontier ℝ (j : Set V))
        ∧ (p j).vertices.map WallComplement.val =
          [(s j).points 0, (s j).points 1, (s j).points 2, (s j).points 0]) ∧
      Nonempty (D.JointSweepCorrection (fun j => A.pathPrefunctor.mapPath (p j)) σ) := by
  classical
  have hm (j : C.joints) := C.exists_positive_isolating_joint_loop j.property (hq j) (hU j)
    (σ j).orientation (hσ j ▸ (σ j).isConormal) (hε j)
  choose s x p hpos hcent hdir hball hskeleton hfront _ hcover hvertices using hm
  refine ⟨s, x, p, fun j => ⟨hpos j, hcent j, hdir j, hball j, hskeleton j, hfront j,
    hvertices j⟩, ?_⟩
  let f := A.pathPrefunctor
  refine D.nonempty_jointSweepCorrection (fun j => f.mapPath (p j)) hk σ ?_ initial hfull hpure
  intro j S hS a ha
  have hv : (f.mapPath (p j)).vertices.map WallComplement.val =
      [(s j).points 0, (s j).points 1, (s j).points 2, (s j).points 0] := by
    simpa only [f, Prefunctor.vertices_mapPath, List.map_map, Function.comp_def,
      WallComplement.wallCoverPrefunctor_obj_val] using
      hvertices j
  have hpoints (z : WallComplement (D.levelSupport (k + 1)))
      (hz : z ∈ (f.mapPath (p j)).vertices) : z.val ∈ convexHull ℝ (range (s j).points) := by
    have hz' := List.mem_map_of_mem (f := WallComplement.val) hz
    rw [hv] at hz'
    apply subset_convexHull ℝ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with h0 | h1 | h2 | h0
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩
    · exact ⟨0, h0.symm⟩
  obtain ⟨y, hy, hy'⟩ := (f.mapPath (p j)).inter_nonempty_of_mem_signedCrossingEvents _
    (convex_convexHull ℝ _) hpoints hS ha
  obtain ⟨Q, hQ, hsub, _⟩ := A.wallCover a.1 y hy'
  rw [hσ]
  exact (hcover j Q (mem_cellsOfCodimension.mp Q.property).1 ⟨y, hy, hQ⟩).trans hsub

end TauCeti.DirectedDiagram.IsAdapted
