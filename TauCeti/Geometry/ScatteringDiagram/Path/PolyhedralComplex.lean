/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.Common
import TauCeti.Analysis.Normed.Affine.Generic
import TauCeti.LinearAlgebra.AffineSpace.Codimension

/-!
# Admissible paths through a finite polyhedral complex

The walls of a finite polyhedral complex leave a nonempty complement, and any two points off
them are joined by an admissible polygonal path for its wall family. Two complexes with off-wall
endpoints at the same ambient points have admissible paths with a common vertex list, which is
how path products of two complexes on different wall families are compared.
-/

public section

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}

/-- Some point lies off every wall of a finite polyhedral complex. -/
theorem nonempty_wallComplement (C : FinitePolyhedralComplex h) :
    Nonempty (WallComplement (fun P : C.walls => (P : Set V))) := by
  have := h.finiteDimensional
  obtain ⟨y, -, hy⟩ := AffineSubspace.exists_mem_open_genericLocus
    (fun P : C.walls => affineSpan ℝ (P : Set V))
    (fun P => (affineSpan ℝ (P : Set V)).ne_top_of_finrank_direction_add_one_eq
      (mem_cellsOfCodimension.mp P.property).2) isOpen_univ Set.univ_nonempty
  exact ⟨⟨y, fun P hP => hy P (subset_affineSpan ℝ _ hP)⟩⟩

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
  have hcell (b : Bool) (P : (A b).walls) := mem_cellsOfCodimension.mp P.property
  obtain ⟨z, e, f, -⟩ := CommonWallComplement.exists_two_edges_in
    (W := fun b (P : (A b).walls) => (P : Set V))
    (fun b P => (A b).isConvexPolyhedron (hcell b P).1) (fun b P => (hcell b P).2)
    ⟨x.val, by rintro (_ | _) P; exacts [hx ▸ x'.notMem P, x.notMem P]⟩
    ⟨y.val, by rintro (_ | _) P; exacts [hy ▸ y'.notMem P, y.notMem P]⟩
    isOpen_univ Set.univ_nonempty
  obtain ⟨x₀, hx₀⟩ := x
  obtain ⟨y₀, hy₀⟩ := y
  obtain ⟨x₁, hx₁⟩ := x'
  obtain ⟨y₁, hy₁⟩ := y'
  obtain rfl : x₀ = x₁ := hx
  obtain rfl : y₀ = y₁ := hy
  exact ⟨(CommonWallComplement.projectPrefunctor true).mapPath (e.toPath.cons f),
    (CommonWallComplement.projectPrefunctor false).mapPath (e.toPath.cons f),
    (CommonWallComplement.vertices_projectPrefunctor true (e.toPath.cons f)).trans
      (CommonWallComplement.vertices_projectPrefunctor false (e.toPath.cons f)).symm⟩

end TauCeti.FinitePolyhedralComplex
