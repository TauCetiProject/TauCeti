/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Path
public import TauCeti.Geometry.ScatteringDiagram.FiniteWallDiagram.Equivalence

/-!
# Equivalence of finite Kontsevich–Soibelman complexes

Use `FiniteWallDiagram.Equivalent` on the underlying finite wall diagrams. Equivalence
is preserved when both KS complexes are truncated to a common lower cutoff.

Adapted from `Mei/Geometry/ScatteringDiagram/Equivalence.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace TauCeti.KSComplex

open WallComplement

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C E : FinitePolyhedralComplex h} {k l : ℕ}

/-- Projecting labels preserves equivalence of finite complexes. -/
theorem equivalent_truncate {D : KSComplex s d ℒ C l} {D' : KSComplex s d ℒ E l}
    (he : D.toFiniteWallDiagram.Equivalent D'.toFiniteWallDiagram) (hkl : k ≤ l) :
    (D.truncate hkl).toFiniteWallDiagram.Equivalent (D'.truncate hkl).toFiniteWallDiagram := by
  rw [truncate_eq_mapLabels, truncate_eq_mapLabels, toFiniteWallDiagram_mapLabels,
    toFiniteWallDiagram_mapLabels]
  exact he.mapLabels _

end TauCeti.KSComplex
