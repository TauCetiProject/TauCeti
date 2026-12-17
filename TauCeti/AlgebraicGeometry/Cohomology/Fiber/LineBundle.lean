/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.RankLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Stalk

/-!
# Fibre cohomology of line bundles

For a line bundle with vanishing first cohomology on a residue fibre, its space of
sections has finrank given by the Euler-characteristic degree and the first-cohomology
finrank of the structure sheaf, when the fibre has only constant global functions.

For a proper flat family over a locally Noetherian base, the locus of fibres with
vanishing positive-degree cohomology and prescribed degree-zero finrank is open.
-/

public section

open AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)

/-- On a residue fibre of a universally closed family with geometrically reduced and
geometrically connected fibres, vanishing of first cohomology makes the degree-zero finrank
equal to the Euler-characteristic degree plus one minus the first-cohomology finrank of the
structure sheaf. For a smooth proper curve fibre this is the degree plus one minus the genus. -/
theorem fiberCohomologyFinrank_zero_eq_eulerDegree_add_one_sub_genus
    [UniversallyClosed f] [GeometricallyReduced f] [GeometricallyConnected f] (s : S)
    (hL : Subsingleton (Scheme.Modules.Cohomology
      ((InvertibleSheaf.pullback (f.fiberι s)).obj L).obj 1)) :
    let := f.fiberOverSpecResidueField s
    (fiberCohomologyFinrank L.obj f 0 s : ℤ) =
      ((InvertibleSheaf.pullback (f.fiberι s)).obj L).eulerDegree (S.residueField s) + 1 -
        Module.finrank (S.residueField s)
          (Scheme.Modules.Cohomology (trivial (f.fiber s)).obj 1) := by
  let := f.fiberOverSpecResidueField s
  let : UniversallyClosed (f.fiber s ↘ Spec (S.residueField s)) :=
    f.universallyClosed_fiberToSpecResidueField s
  let : GeometricallyReduced (f.fiber s ↘ Spec (S.residueField s)) :=
    inferInstanceAs (GeometricallyReduced (f.fiberToSpecResidueField s))
  let : GeometricallyConnected (f.fiber s ↘ Spec (S.residueField s)) :=
    inferInstanceAs (GeometricallyConnected (f.fiberToSpecResidueField s))
  rw [fiberCohomologyFinrank_def, ← InvertibleSheaf.pullback_obj_obj]
  exact finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_subsingleton _ hL
    (Scheme.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected
      (f.fiber s) (S.residueField s))

/-- The degree-zero fibre cohomology finrank locus of a line bundle on a proper flat family
over a locally Noetherian base is open. -/
theorem isOpen_zeroHigherFiberCohomologyFinrankLocus
    [IsLocallyNoetherian S] [IsProper f] [Flat f] (r : ℕ) :
    IsOpen (L.obj.zeroHigherFiberCohomologyFinrankLocus f r) :=
  L.obj.isOpen_zeroHigherFiberCohomologyFinrankLocus f (fun x ↦ L.obj.flat_stalk_over_stalk f x) r

end TauCeti.AlgebraicGeometry.InvertibleSheaf
