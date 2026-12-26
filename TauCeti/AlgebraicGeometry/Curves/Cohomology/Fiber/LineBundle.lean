/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.Composition
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic

/-!
# Fibre cohomology of line bundles on smooth proper curves

On geometrically connected smooth proper curve fibres, positive-degree cohomology
vanishes wherever the degree exceeds the canonical degree.

-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.IsPullback Limits Topology
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)

/-- On a proper smooth family of geometrically connected curves, a line bundle whose
degree on the residue fibre exceeds twice its genus minus two has zero cohomology
on that fibre in every positive degree. -/
theorem subsingleton_cohomology_fiber_of_two_mul_genus_sub_two_lt_eulerDegree_of_pos
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] (s : S)
    (hL : let := f.fiberOverSpecResidueField s
      2 * (Module.finrank (S.residueField s)
        (Scheme.Modules.Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
        ((InvertibleSheaf.pullback (f.fiberι s)).obj L).eulerDegree (S.residueField s))
    (n : ℕ) (hn : 0 < n) :
    Subsingleton (Scheme.Modules.Cohomology
      ((InvertibleSheaf.pullback (f.fiberι s)).obj L).obj n) := by
  let := f.fiberOverSpecResidueField s
  let : IsProper (f.fiber s ↘ Spec (S.residueField s)) := f.isProper_fiberToSpecResidueField s
  let : SmoothOfRelativeDimension 1 (f.fiber s ↘ Spec (S.residueField s)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (f.fiberToSpecResidueField s))
  let : GeometricallyConnected (f.fiber s ↘ Spec (S.residueField s)) :=
    inferInstanceAs (GeometricallyConnected (f.fiberToSpecResidueField s))
  exact subsingleton_cohomology_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree_of_pos
    ((InvertibleSheaf.pullback (f.fiberι s)).obj L) hL n hn

end TauCeti.AlgebraicGeometry.InvertibleSheaf
