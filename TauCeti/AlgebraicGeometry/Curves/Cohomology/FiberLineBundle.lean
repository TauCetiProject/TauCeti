/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.RankLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Fibre cohomology of line bundles on smooth proper curves

On geometrically connected smooth proper curve fibres, positive-degree cohomology
vanishes wherever the degree exceeds the canonical degree. On these curves the
nonspecial dimension of sections is the fibre degree plus one minus the genus.

The nonspecial fibre rank locus consists of fibres with vanishing first cohomology
and degree-zero cohomology of rank `r`. It pulls back under Cartesian base change
and is open for a proper smooth family of relative dimension one over a locally
Noetherian base, with no connectedness condition. These opens give the constant fibre
rank needed by complete linear systems.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.IsPullback Limits Topology
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : InvertibleSheaf X)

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
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (S.fromSpecResidueField s))
      inferInstance
  let : GeometricallyConnected (f.fiber s ↘ Spec (S.residueField s)) :=
    inferInstanceAs (GeometricallyConnected (f.fiberToSpecResidueField s))
  exact subsingleton_cohomology_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree_of_pos
    ((InvertibleSheaf.pullback (f.fiberι s)).obj L) hL n hn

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

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S)

/-- On a proper smooth curve family, vanishing of the first cohomology of a quasi-coherent
module on a fibre is equivalent to vanishing of all positive-degree cohomology. -/
theorem nonspecialFiberRankLocus_eq_zeroHigherFiberCohomologyRankLocus
    [IsProper f] [SmoothOfRelativeDimension 1 f] [M.IsQuasicoherent] (r : ℕ) :
    M.nonspecialFiberRankLocus f r = M.zeroHigherFiberCohomologyRankLocus f r := by
  ext s
  rw [mem_nonspecialFiberRankLocus_iff, mem_zeroHigherFiberCohomologyRankLocus_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hv n hn
    by_cases h : n = 1
    · simpa only [h] using hv
    · let := f.fiberOverSpecResidueField s
      let : IsProper (f.fiber s ↘ Spec (S.residueField s)) := f.isProper_fiberToSpecResidueField s
      let : SmoothOfRelativeDimension 1 (f.fiber s ↘ Spec (S.residueField s)) :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (S.fromSpecResidueField s))
          inferInstance
      exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_smooth (S.residueField s)
        ((Scheme.Modules.pullback (f.fiberι s)).obj M) n (by omega)
  · exact fun hv ↦ hv 1 Nat.one_pos

/-- For a proper smooth curve family over a locally Noetherian base, the nonspecial rank
locus of a finitely presented quasi-coherent module flat over the base is open. -/
theorem isOpen_nonspecialFiberRankLocus [IsProper f] [SmoothOfRelativeDimension 1 f]
    [IsLocallyNoetherian S] [M.IsFinitePresentation]
    (hM : ∀ x, letI := M.stalkModuleOver f x
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) (r : ℕ) :
    IsOpen (M.nonspecialFiberRankLocus f r) := by
  rw [nonspecialFiberRankLocus_eq_zeroHigherFiberCohomologyRankLocus M f r]
  exact M.isOpen_zeroHigherFiberCohomologyRankLocus f hM r

end AlgebraicGeometry.Scheme.Modules

/-- The nonspecial rank locus of a line bundle on a proper smooth curve family over a
locally Noetherian base is open. -/
theorem TauCeti.AlgebraicGeometry.InvertibleSheaf.isOpen_nonspecialFiberRankLocus
    {X S : Scheme.{u}} (f : X ⟶ S) (L : InvertibleSheaf X)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [IsLocallyNoetherian S] (r : ℕ) :
    IsOpen (L.obj.nonspecialFiberRankLocus f r) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  exact L.obj.isOpen_nonspecialFiberRankLocus f (fun x ↦ L.obj.flat_stalk_over_stalk f x) r
