/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import Mathlib.RingTheory.Length

import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Tilde.Stalk
import TauCeti.RingTheory.Length.Support

/-!
# Finite length of cohomology for proper morphisms supported at a closed point

For a proper morphism to a Noetherian local affine scheme that is an isomorphism away from
the closed point, positive coherent cohomology has finite length over the base ring.
Properness makes cohomology finite, and the iso-locus condition confines its support to the
closed point. These lengths give finite numerical invariants for modifications over that point.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Positive coherent cohomology on a proper scheme over a Noetherian local ring has finite
length if the structure morphism is an isomorphism away from the closed point. -/
theorem isFiniteLength_cohomology_succ_of_isProper {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {X : Scheme.{u}} [X.Over (Spec (.of A))]
    [IsProper (X ↘ Spec (.of A))]
    (h : (X ↘ Spec (.of A)).centre ⊆ {IsLocalRing.closedPoint A})
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    IsFiniteLength A (Cohomology M (q + 1)) := by
  have := Scheme.Modules.finite_cohomology_of_isProper A M (q + 1)
  apply Module.isFiniteLength_iff_supportDim_le_zero.mpr
  apply Module.supportDim_nonpos_of_support_subsingleton
  refine (Set.subsingleton_singleton (a := IsLocalRing.closedPoint A)).anti ?_
  intro p hp
  by_contra hpc
  let f := X ↘ Spec (.of A)
  have hpiso : p ∈ f.isoLocus := by
    apply f.mem_isoLocus_iff_notMem_centre.mpr
    exact fun hp ↦ hpc (h hp)
  have hz : Subsingleton (((f.higherDirectImage (q + 1)).obj M).presheaf.stalk p) :=
    f.subsingleton_stalk_higherDirectImage_succ M q hpiso
  let H := ModuleCat.of (CommRingCat.of A) (Cohomology M (q + 1))
  let e := M.tildeCohomologyIsoHigherDirectImage A (q + 1)
  have ht : Subsingleton ((tilde H).presheaf.stalk p) :=
    (Scheme.Modules.Hom.stalkₗ_injective_of_mono e.hom p).subsingleton
  exact (Module.notMem_support_iff'.mpr ((tilde.subsingleton_stalk_iff H p).mp ht)) hp

end AlgebraicGeometry.Scheme.Modules
