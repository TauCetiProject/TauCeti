/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module


public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.RankLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.AlgebraicGeometry.Fibers.Composition

/-!
# Fibre cohomology on smooth proper curves

For a quasi-coherent module on a smooth proper curve, fibre cohomology vanishes above degree
one. Consequently the nonspecial finrank locus equals the locus on which all positive-degree
cohomology vanishes and the space of sections has prescribed finrank. The finrank equals
the dimension when the space of sections is finite dimensional. For finitely presented
coefficients with base-flat stalks, this locus is open over a locally Noetherian base.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.IsPullback Limits
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S)

/-- On a proper smooth curve family, vanishing of the first cohomology of a quasi-coherent
module on a fibre is equivalent to vanishing of all positive-degree cohomology. -/
theorem nonspecialFiberFinrankLocus_eq_zeroHigherFiberCohomologyFinrankLocus
    [IsProper f] [SmoothOfRelativeDimension 1 f] [M.IsQuasicoherent] (r : ℕ) :
    M.nonspecialFiberFinrankLocus f r = M.zeroHigherFiberCohomologyFinrankLocus f r := by
  ext s
  rw [mem_nonspecialFiberFinrankLocus_iff, mem_zeroHigherFiberCohomologyFinrankLocus_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hv n hn
    by_cases h : n = 1
    · simpa only [h] using hv
    · let := f.fiberOverSpecResidueField s
      let : IsProper (f.fiber s ↘ Spec (S.residueField s)) := f.isProper_fiberToSpecResidueField s
      let : SmoothOfRelativeDimension 1 (f.fiber s ↘ Spec (S.residueField s)) :=
        f.smoothOfRelativeDimension_fiberToSpecResidueField s
      exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_smooth (S.residueField s)
        ((Scheme.Modules.pullback (f.fiberι s)).obj M) n (by omega)
  · exact fun hv ↦ hv 1 Nat.one_pos

/-- For a proper smooth curve family over a locally Noetherian base, the nonspecial finrank
locus of a finitely presented quasi-coherent module flat over the base is open. -/
theorem isOpen_nonspecialFiberFinrankLocus [IsProper f] [SmoothOfRelativeDimension 1 f]
    [IsLocallyNoetherian S] [M.IsFinitePresentation]
    (hM : ∀ x, letI := M.stalkModuleOver f x
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) (r : ℕ) :
    IsOpen (M.nonspecialFiberFinrankLocus f r) := by
  rw [nonspecialFiberFinrankLocus_eq_zeroHigherFiberCohomologyFinrankLocus M f r]
  exact M.isOpen_zeroHigherFiberCohomologyFinrankLocus f hM r

end AlgebraicGeometry.Scheme.Modules
