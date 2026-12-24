/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.RankLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Twist
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk

/-!
# Fibre cohomology of line bundles

For a line bundle with vanishing first cohomology on a residue fibre, its space of
sections has finrank given by the Euler-characteristic degree and the first-cohomology
finrank of the structure sheaf, for a universally closed family with geometrically
reduced and geometrically connected fibres.

For a proper flat family over a locally Noetherian base, the locus where fibre cohomology
has prescribed finrank in one degree and vanishes in all other degrees is open. Requiring
first cohomology to vanish with prescribed degree-zero finrank also gives an open locus.
-/

public section

open AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)

/-- Twisting a line bundle by a pullback from the base preserves the single-degree finrank
locus: the base line bundle becomes trivial on every residue fibre. -/
theorem singleDegreeFiberCohomologyFinrankLocus_congr {f : X ⟶ S} {L M : InvertibleSheaf X}
    (N : InvertibleSheaf S) (h : LineBundleClass.mk L = LineBundleClass.mk M *
      LineBundleClass.pullback f (LineBundleClass.mk N)) (j r : ℕ) :
    L.obj.singleDegreeFiberCohomologyFinrankLocus f j r =
      M.obj.singleDegreeFiberCohomologyFinrankLocus f j r := by
  ext s
  obtain ⟨e⟩ := nonempty_iso_on_fiber_of_mk_eq_mul_pullback h s
  let := f.fiberOverSpecResidueField s
  simp only [mem_singleDegreeFiberCohomologyFinrankLocus_iff, fiberCohomologyFinrank_def,
    subsingleton_cohomology_congr e, finrank_cohomology_congr _ e]

/-- Twisting a line bundle by a pullback from the base preserves the nonspecial finrank locus. -/
theorem nonspecialFiberFinrankLocus_congr {f : X ⟶ S} {L M : InvertibleSheaf X}
    (N : InvertibleSheaf S) (h : LineBundleClass.mk L = LineBundleClass.mk M *
      LineBundleClass.pullback f (LineBundleClass.mk N)) (r : ℕ) :
    L.obj.nonspecialFiberFinrankLocus f r = M.obj.nonspecialFiberFinrankLocus f r := by
  ext s
  obtain ⟨e⟩ := nonempty_iso_on_fiber_of_mk_eq_mul_pullback h s
  let := f.fiberOverSpecResidueField s
  simp only [mem_nonspecialFiberFinrankLocus_iff, fiberCohomologyFinrank_def,
    subsingleton_cohomology_congr e, finrank_cohomology_congr _ e]

/-- On a residue fibre of a universally closed family with geometrically reduced and
geometrically connected fibres, vanishing of first cohomology makes the degree-zero finrank
equal to the Euler-characteristic degree plus one minus the first-cohomology finrank of the
structure sheaf. For a smooth proper curve fibre this is the degree plus one minus the genus. -/
theorem fiberCohomologyFinrank_zero_eq_eulerDegree_add_one_sub_genus_of_subsingleton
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

/-- On a proper flat family over a locally Noetherian base, the locus where fibre cohomology
of a line bundle has finrank `r` in degree `j` and vanishes in every other degree is open. -/
theorem isOpen_singleDegreeFiberCohomologyFinrankLocus
    [IsLocallyNoetherian S] [IsProper f] [Flat f] (j r : ℕ) :
    IsOpen (L.obj.singleDegreeFiberCohomologyFinrankLocus f j r) :=
  L.obj.isOpen_singleDegreeFiberCohomologyFinrankLocus f
    (fun x ↦ L.obj.flat_stalk_over_target f x) j r

/-- The nonspecial finrank locus of a line bundle on a flat proper family over a
locally Noetherian base is open. -/
theorem isOpen_nonspecialFiberFinrankLocus
    [IsProper f] [Flat f] [IsLocallyNoetherian S] (r : ℕ) :
    IsOpen (L.obj.nonspecialFiberFinrankLocus f r) :=
  L.obj.isOpen_nonspecialFiberFinrankLocus f (fun x ↦ L.obj.flat_stalk_over_target f x) r

end TauCeti.AlgebraicGeometry.InvertibleSheaf
