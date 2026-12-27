/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.RationalCover
import TauCeti.CategoryTheory.Sites.IsSheafFor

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
* `TauCeti.AffinoidSubdomain.isSheafFor_ofArrows_of_isRationalDomain` uses the same descent
  argument for a standard refinement of a rational cover.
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
  refine Presieve.isSheafFor_ofArrows_of_factorsThru _
    (fun i ↦ Presieve.ofArrows (fun j ↦ U i ⊓ V j) fun _ ↦ homOfLE inf_le_left)
    (fun i ↦ isSeparatedFor_of_finite_cover _ (fun _ ↦ inf_le_left)
      (fun x hx ↦ (hcov x).imp fun _ hj ↦ (mem_inf _ _ x).mpr ⟨hx, hj⟩) _
      fun j ↦ Presieve.ofArrows.mk j)
    (isSheafFor_ofArrows_of_isRationalDomain V hV hcov) ?_ fun i ↦ ?_
  · rintro _ _ ⟨j⟩
    obtain ⟨i, hij⟩ := href j
    exact ⟨U i, homOfLE hij, _, Presieve.ofArrows.mk i, Subsingleton.elim _ _⟩
  · rintro _ _ ⟨j⟩
    exact ⟨V j, homOfLE inf_le_right, _, Presieve.ofArrows.mk j, Subsingleton.elim _ _⟩

end TauCeti.AffinoidSubdomain
