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

For a diagram consistent through order `k`, choose a small positive triangle
at each joint of a complex adapted at order `k + 1`. Its order-`k + 1` path
product gives the obstruction coefficient via the logarithm. The linear terms
in degree `k + 1` come from full hyperplanes. At a correction stage this follows
from full initial supports and pure lower-order birth logarithms on other walls.
The resulting correction family uses the same conormal orientations for the triangles
and for the negative-ray sweeps. The radii can be prescribed independently at each joint.

This uses the directed meridians from
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Meridian.lean` and the joint sweep family from
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Boundary.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set TauCeti.BCHGroup TauCeti.CompletedGroup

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

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))

/-- For a diagram consistent through order `k` whose degree-`k + 1` linear terms
come from full hyperplanes, an adapted complex at order `k + 1` supplies arbitrarily
small positive triangular meridians and outgoing sweep corrections. Choose the
radii within the local Stokes bound for any compatible wall presentation to compute
the joint logarithms from the order-`k + 1` path products of the mapped boundaries.
Each triangle uses the prescribed complementary direction and conormal orientation. -/
theorem exists_jointSweepCorrection
    (A : D.IsAdapted (k + 1) C) (hk : D.IsLevelConsistent k)
    (σ : C.joints → OrientedCell h 2) (hσ : ∀ j, (σ j).carrier = (j : Set V))
    (q : C.joints → V) (hq : ∀ j : C.joints, q j ∈ intrinsicInterior ℝ (j : Set V))
    (U : C.joints → Submodule ℝ V)
    (hU : ∀ j : C.joints, IsCompl (affineSpan ℝ (j : Set V)).direction (U j))
    (ε : C.joints → ℝ) (hε : ∀ j, 0 < ε j)
    (hfull : ∀ n : Γ, d.degree n = (k + 1 : ℕ) → ∀ j : D.active (k + 1),
      homogeneousComponent (d.truncatedGrading ℒℚ (k + 1)) n
        (log (L := d.truncatedLie ℒℚ (k + 1))
          (projection (k + 1) (D.wall j).label)) ≠ 0 →
      ∃ b, D.levelSupport (k + 1) j = {v | D.levelNormal (k + 1) j v = b}) :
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
  have hm (j : C.joints) := A.exists_positive_isolating_joint_loop j.property (hq j) (hU j)
    (σ j).orientation (hσ j ▸ (σ j).isConormal) (hε j)
  choose s x p hpos hcent hdir hball hskeleton hfront _ hactive hvertices using hm
  refine ⟨s, x, p, fun j => ⟨hpos j, hcent j, hdir j, hball j, hskeleton j, hfront j,
    hvertices j⟩, ?_⟩
  refine D.nonempty_jointSweepCorrection (fun j => A.pathPrefunctor.mapPath (p j)) hk σ ?_ hfull
  intro j S hS a ha
  have hv : (A.pathPrefunctor.mapPath (p j)).vertices.map WallComplement.val =
      [(s j).points 0, (s j).points 1, (s j).points 2, (s j).points 0] := by
    rw [Quiver.Path.vertices_map_val_wallCoverPrefunctor, hvertices j]
  have hpoints (z : WallComplement (D.levelSupport (k + 1)))
      (hz : z ∈ (A.pathPrefunctor.mapPath (p j)).vertices) :
      z.val ∈ convexHull ℝ (range (s j).points) := by
    have hz' := List.mem_map_of_mem (f := WallComplement.val) hz
    rw [hv] at hz'
    apply subset_convexHull ℝ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with h0 | h1 | h2 | h0
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩
    · exact ⟨0, h0.symm⟩
  obtain ⟨y, hy, hy'⟩ :=
    (A.pathPrefunctor.mapPath (p j)).inter_nonempty_of_mem_signedCrossingEvents _
      (convex_convexHull ℝ _) hpoints hS ha
  rw [hσ]
  exact hactive j a.1 ⟨y, hy, hy'⟩

end TauCeti.DirectedDiagram.IsAdapted
