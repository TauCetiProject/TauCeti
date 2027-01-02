/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Tilde.Stalk
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.Length.Support

/-!
# Finite length of cohomology on modifications of local surfaces

For a modification of a normal Noetherian local surface with reduced source, the positive
cohomology of a coherent module has finite length over the base ring. Indeed, the modification is
an isomorphism outside the closed point, so its positive higher direct images are supported there;
properness makes the cohomology finite. This supplies the finite numerical invariant used in the
reduction of surface singularities to rational singularities.

## References

* The Stacks Project, Situation 54.7.1 (0AX8), and Lemma 54.8.5 (0B4P).
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

/-- Positive coherent cohomology on a modification with reduced source of a normal Noetherian
local scheme of dimension at most two has finite length over the base ring. -/
theorem isFiniteLength_cohomology_of_ringKrullDim_le_two {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    {X : Scheme.{u}} [IsReduced X] [X.Over (Spec (.of A))]
    [IsModification (X ↘ Spec (.of A))] (hA : ringKrullDim A ≤ 2)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    IsFiniteLength A (Cohomology M (q + 1)) := by
  have := Scheme.Modules.finite_cohomology_of_isProper A M (q + 1)
  apply Module.isFiniteLength_iff_supportDim_le_zero.mpr
  apply Module.supportDim_nonpos_of_support_subsingleton
  refine (Set.subsingleton_singleton (a := IsLocalRing.closedPoint A)).anti ?_
  intro p hp
  by_contra hpc
  have hpne : p ≠ IsLocalRing.closedPoint A := fun h ↦ hpc (Set.mem_singleton_iff.mpr h)
  let f := X ↘ Spec (.of A)
  have hpiso : p ∈ f.isoLocus := by
    by_contra h
    have hcl := f.centre_subset_closedPoints
      ((topologicalKrullDim_Spec (.of A)).trans_le hA)
      (by simpa using f.mem_isoLocus_iff_notMem_centre.not.mp h)
    exact hpne (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hcl)))
  have hz : Subsingleton (((f.higherDirectImage (q + 1)).obj M).presheaf.stalk p) :=
    f.subsingleton_stalk_higherDirectImage_succ M q hpiso
  let H := ModuleCat.of (CommRingCat.of A) (Cohomology M (q + 1))
  let e := M.tildeCohomologyIsoHigherDirectImage A (q + 1)
  have ht : Subsingleton ((tilde H).presheaf.stalk p) :=
    (Scheme.Modules.Hom.stalkₗ_injective_of_mono e.hom p).subsingleton
  exact (Module.notMem_support_iff'.mpr ((tilde.subsingleton_stalk_iff H p).mp ht)) hp

end TauCeti.AlgebraicGeometry.IsModification
