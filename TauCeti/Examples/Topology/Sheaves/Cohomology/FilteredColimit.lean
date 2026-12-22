/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Sheaves.Cohomology.FilteredColimit

/-!
# Examples: cohomology and filtered colimits of sheaves

The commutation of sheaf cohomology with filtered colimits, for a quasi-compact open subset of an
affine scheme and for a finite discrete space.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

/-- The cohomology of a quasi-compact open subset of `Spec R` commutes with small filtered colimits
of abelian sheaves on the Zariski site. -/
example (R : Type u) [CommRing R] (U : Opens (TopCat.of (PrimeSpectrum R)))
    (hU : IsCompact (U : Set (PrimeSpectrum R))) (n : ℕ) (I : Type u) [SmallCategory I]
    [IsFiltered I] :
    PreservesColimitsOfShape I
      (Sheaf.cohomologyPresheafFunctor.{u}
        (Opens.grothendieckTopology (TopCat.of (PrimeSpectrum R))) n ⋙
          (evaluation _ _).obj (op U)) :=
  TauCeti.Topology.preservesColimitsOfShape_cohomologyPresheafFunctor
    (X := TopCat.of (PrimeSpectrum R)) hU n I

/-- The cohomology of a finite discrete space commutes with small filtered colimits of abelian
sheaves. -/
example (n m : ℕ) (I : Type) [SmallCategory I] [IsFiltered I] :
    PreservesColimitsOfShape I
      (Sheaf.functorH (Opens.grothendieckTopology (TopCat.of (Fin m))) n :
        Sheaf (Opens.grothendieckTopology (TopCat.of (Fin m))) AddCommGrpCat.{0} ⥤
          AddCommGrpCat.{0}) :=
  haveI : PrespectralSpace (Fin m) := .of_isTopologicalBasis isTopologicalBasis_opens
    fun U _ ↦ U.toFinite.isCompact
  haveI : QuasiSeparatedSpace (Fin m) := ⟨fun U V _ _ _ _ ↦ (U ∩ V).toFinite.isCompact⟩
  TauCeti.Topology.preservesColimitsOfShape_functorH (X := TopCat.of (Fin m)) n I
