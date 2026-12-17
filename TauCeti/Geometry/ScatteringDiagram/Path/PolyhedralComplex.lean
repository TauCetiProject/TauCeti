/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.Common

/-!
# Admissible paths through a finite polyhedral complex

Any two points off the walls of a finite polyhedral complex are joined by an admissible
polygonal path for its wall family. Two complexes with off-wall endpoints at the same ambient
points have admissible paths with a common vertex list, which is how path products of two
complexes on different wall families are compared.
-/

public section

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}

/-- Any two points off the walls of a finite polyhedral complex admit an admissible path. -/
theorem nonempty_admissiblePLPath (C : FinitePolyhedralComplex h)
    (x y : WallComplement (fun P : C.walls => (P : Set V))) : Nonempty (AdmissiblePLPath x y) :=
  AdmissiblePLPath.nonempty
    (fun P : C.walls => C.isConvexPolyhedron (mem_cellsOfCodimension.mp P.property).1)
    (fun P => (mem_cellsOfCodimension.mp P.property).2) x y

/-- Off-wall endpoints of two finite polyhedral complexes at the same ambient points are joined
by admissible paths in the two complexes with the same vertex list. -/
theorem exists_admissiblePLPath_vertices_map_val_eq (C E : FinitePolyhedralComplex h)
    {x y : WallComplement (fun P : C.walls => (P : Set V))}
    {x' y' : WallComplement (fun P : E.walls => (P : Set V))}
    (hx : x.val = x'.val) (hy : y.val = y'.val) :
    ∃ (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
      p.vertices.map WallComplement.val = q.vertices.map WallComplement.val := by
  let A : Bool → FinitePolyhedralComplex h := fun b => cond b C E
  have hxA : ∀ (b : Bool) (P : (A b).walls), x.val ∉ (P : Set V) := by
    rintro (_ | _) P
    exacts [hx ▸ x'.notMem P, x.notMem P]
  have hyA : ∀ (b : Bool) (P : (A b).walls), y.val ∉ (P : Set V) := by
    rintro (_ | _) P
    exacts [hy ▸ y'.notMem P, y.notMem P]
  obtain ⟨z, hz, hseg⟩ := (dense_common_admissibleSegments (fun b (P : (A b).walls) => (P : Set V))
    (fun b P => (A b).isConvexPolyhedron (mem_cellsOfCodimension.mp P.property).1)
    (fun b P => (mem_cellsOfCodimension.mp P.property).2) hxA hyA).nonempty
  obtain ⟨hC₁, hC₂⟩ := hseg true
  obtain ⟨hE₁, hE₂⟩ := hseg false
  obtain ⟨x₀, hx₀⟩ := x
  obtain ⟨y₀, hy₀⟩ := y
  obtain ⟨x₁, hx₁⟩ := x'
  obtain ⟨y₁, hy₁⟩ := y'
  obtain rfl : x₀ = x₁ := hx
  obtain rfl : y₀ = y₁ := hy
  refine ⟨(Quiver.Hom.toPath (PLift.up hC₁)).cons (PLift.up hC₂),
    (Quiver.Hom.toPath (PLift.up hE₁)).cons (PLift.up hE₂), ?_⟩
  simp

end TauCeti.FinitePolyhedralComplex
