/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Basic

/-!
# Admissible paths through a finite polyhedral complex

Any two points off the walls of a finite polyhedral complex are joined by an admissible
polygonal path for its wall family.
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

end TauCeti.FinitePolyhedralComplex
