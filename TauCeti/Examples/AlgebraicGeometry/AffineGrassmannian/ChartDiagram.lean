/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.ChartDiagram

/-!
# Checks for the diagram of lattice charts and its functors of points

At pole order zero the only bounded lattice is the standard lattice, so the chart of pole order zero
has exactly one point in every algebra. For `n = 0` the same holds at every pole order.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry PowerSeries LaurentSeries

namespace TauCeti.AffineGrassmannian.ChartDiagramExamples

open ProjectiveLattice

variable (R : Type u) [CommRing R] (A : CommAlgCat.{u} R)

/-- The chart of pole order zero has exactly one point in every algebra, that of the standard
lattice. -/
example (n : ℕ) :
    Nonempty (Unique ((opOp _ ⋙ (CommAlgCat.pointsFunctor R).obj
      ((latticeChartDiagram R n).obj 0)).obj A)) := by
  let : Unique ((boundedLatticeSubfunctor R n 0).toFunctor.obj A) :=
    { default := ⟨standard A⟦X⟧ A⸨X⸩ (Fin n), isBounded_zero_iff.mpr rfl⟩
      uniq := fun Λ ↦ Subtype.ext (isBounded_zero_iff.mp Λ.property) }
  exact ⟨((boundedLatticeSubfunctorIso R n 0).app A).toEquiv.symm.unique⟩

/-- For `n = 0`, every chart has exactly one point in every algebra. -/
example (N : ℕ) :
    Nonempty (Unique ((opOp _ ⋙ (CommAlgCat.pointsFunctor R).obj
      ((latticeChartDiagram R 0).obj N)).obj A)) := by
  let : Unique ((boundedLatticeSubfunctor R 0 N).toFunctor.obj A) :=
    { default := ⟨standard A⟦X⟧ A⸨X⸩ (Fin 0), (isBounded_zero_iff.mpr rfl).mono N.zero_le⟩
      uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
  exact ⟨((boundedLatticeSubfunctorIso R 0 N).app A).toEquiv.symm.unique⟩

end TauCeti.AffineGrassmannian.ChartDiagramExamples
