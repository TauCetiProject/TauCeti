/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.AlgebraicGeometry.Fibers.Composition

/-!
# Fibre degrees of dual line bundles

On a smooth proper family of curves, the dual of a line bundle has the opposite degree on every
integral residue fibre (`TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_fiber_dual`).
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory

namespace TauCeti.AlgebraicGeometry

universe u

/-- On a smooth proper family of curves, the dual of a line bundle has the opposite degree on
every integral residue fibre. -/
@[simp]
theorem InvertibleSheaf.eulerDegree_fiber_dual {S X : Scheme.{u}} {f : X ⟶ S} [IsProper f]
    [SmoothOfRelativeDimension 1 f] (L : InvertibleSheaf X) (y : S) [IsIntegral (f.fiber y)] :
    letI := f.fiberOverSpecResidueField y
    ((InvertibleSheaf.pullback (f.fiberι y)).obj L.dual).eulerDegree (S.residueField y) =
      -((InvertibleSheaf.pullback (f.fiberι y)).obj L).eulerDegree (S.residueField y) := by
  let := f.fiberOverSpecResidueField y
  let K := S.residueField y
  have : IsProper (f.fiber y ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (f.fiberToSpecResidueField y))
  have : SmoothOfRelativeDimension 1 (f.fiber y ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (f.fiberToSpecResidueField y))
  have (j : ℕ) : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (f.fiber y)).obj j) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth _ j
  rw [InvertibleSheaf.eulerDegree_congr K ((SheafOfModules.isInvertible _).ι.mapIso
    (L.pullbackDualIso (f.fiberι y))), InvertibleSheaf.eulerDegree_dual]

end TauCeti.AlgebraicGeometry
