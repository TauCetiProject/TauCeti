/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.RationalCover

/-!
# Gluing on affinoid covers with a rational refinement

A finite rational refinement suffices to glue compatible sections on an affinoid cover.

## Main results

* `TauCeti.AffinoidSubdomain.isSheafFor_ofArrows_of_rationalRefinement`: for an affinoid algebra
  over a complete nontrivially valued ultrametric field, the coordinate presheaf satisfies the
  sheaf condition on an affinoid cover of the whole space with a finite rational refinement.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §8.2.1/1.
* S. Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105, §4.3.
* `TauCeti.AffinoidSubdomain.isSheafFor_ofArrows_of_refinement` supplies the descent
  argument for any finite affinoid refinement on which gluing holds.
-/

public section

open CategoryTheory

namespace TauCeti.AffinoidSubdomain

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)]

/-- Let `U` be a family of affinoid subdomains of `Sp A`. Suppose a finite family `V` of
rational domains covers `Sp A` and each `V j` lies in some `U i`. Then the coordinate presheaf
of affinoid subdomains, viewed as a presheaf of types, satisfies the sheaf condition for `U`. -/
theorem isSheafFor_ofArrows_of_rationalRefinement
    {ι κ : Type*} [Finite κ] (U : ι → AffinoidSubdomain K A)
    (V : κ → AffinoidSubdomain K A)
    (hV : ∀ j, IsRationalDomain K (V j : Set (MaximalSpectrum A)))
    (hcov : ∀ x, ∃ j, x ∈ V j) (href : ∀ j, ∃ i, V j ≤ U i) :
    (Presieve.ofArrows U fun _ ↦ homOfLE le_top).IsSheafFor (presheaf ⋙ forget (CommAlgCat K)) := by
  exact isSheafFor_ofArrows_of_refinement U V
    (fun _ ↦ le_top) (fun _ ↦ le_top) (fun x _ ↦ hcov x) href
    (isSheafFor_ofArrows_of_isRationalDomain V hV hcov)

end TauCeti.AffinoidSubdomain
