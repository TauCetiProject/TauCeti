/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Loci
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Fibre cohomology in relative dimension at most one

For a quasi-coherent module on a separated family of finite type of relative dimension at most
one, fibre cohomology vanishes above degree one. Thus the nonspecial finrank locus equals the
locus on which all positive-degree cohomology vanishes and sections have prescribed finrank.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.IsPullback Limits
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S)

/-- For a separated family of finite type of relative dimension at most one, the nonspecial
finrank locus of a quasi-coherent module equals the locus where positive-degree fibre cohomology
vanishes and sections have finrank `r`. -/
theorem nonspecialFiberFinrankLocus_eq_singleDegreeFiberCohomologyFinrankLocus_zero
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [RelativeDimensionLE 1 f] [M.IsQuasicoherent] (r : ℕ) :
    M.nonspecialFiberFinrankLocus f r = M.singleDegreeFiberCohomologyFinrankLocus f 0 r := by
  ext s
  rw [mem_nonspecialFiberFinrankLocus_iff, mem_singleDegreeFiberCohomologyFinrankLocus_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hv n hn
    by_cases h : n = 1
    · simpa only [h] using hv
    · let := f.fiberOverSpecResidueField s
      let : IsSeparated (f.fiber s ↘ Spec (S.residueField s)) :=
        inferInstanceAs (IsSeparated (pullback.snd f (S.fromSpecResidueField s)))
      let : LocallyOfFiniteType (f.fiber s ↘ Spec (S.residueField s)) :=
        inferInstanceAs (LocallyOfFiniteType (f.fiberToSpecResidueField s))
      let : QuasiCompact (f.fiber s ↘ Spec (S.residueField s)) :=
        inferInstanceAs (QuasiCompact (pullback.snd f (S.fromSpecResidueField s)))
      have : (f.fiber s).IsSeparated :=
        Scheme.IsSeparated.of_isSeparated (f.fiber s ↘ Spec (S.residueField s))
      have : IsNoetherian (f.fiber s) :=
        isNoetherian_of_finiteType (f.fiber s ↘ Spec (S.residueField s))
      exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one
        ((Scheme.Modules.pullback (f.fiberι s)).obj M)
        (RelativeDimensionLE.topologicalKrullDim_fiber_le s) n (by omega)
  · exact fun hv ↦ hv 1 Nat.one_ne_zero

end AlgebraicGeometry.Scheme.Modules
