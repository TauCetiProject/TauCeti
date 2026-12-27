/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Refinement
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.StandardCover
public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Refinement

import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Subdomain

/-!
# Gluing along finite rational covers of an affinoid space

Let `A` be an affinoid algebra over a complete nonarchimedean field `K`. This file shows that the
coordinate presheaf of affinoid subdomains of `Sp A` satisfies the sheaf condition for every finite
cover of `Sp A` by rational domains: sections on the members that agree on overlaps glue uniquely
to an element of `A`. This is the degree-zero part of Tate's acyclicity theorem for such covers
([BGR, 8.2.1/1]). Nilpotents are retained.

The members of the cover are rational domains, but need not be standard ones. The result rests on
the standard rational refinement of such a cover
(`TauCeti.IsAffinoidAlgebra.exists_span_eq_top_forall_subset_of_isRationalDomain`), gluing along
the standard rational cover `TauCeti.AffinoidSubdomain.standardCover`
(`TauCeti.AffinoidSubdomain.isSheafFor_ofArrows_of_span_eq_top`) and
separatedness for finite affinoid covers
(`TauCeti.AffinoidSubdomain.isSeparatedFor_of_finite_cover`).

The argument is adapted from the adic gluing along rational covers,
`TauCeti.ValuationSpectrum.isSheafFor_ofArrows_spaRationalOpens_of_iSup_eq_of_laurentGluing`, in
its case of a cover of the whole spectrum, proved in
`TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Cover`: refine by a standard
rational cover, glue along it, and conclude by `Presieve.isSheafFor_ofArrows_of_factorsThru`. What
changed: the points are the classical points of `Sp A`, the refinement is the classical one above,
and separatedness on each member comes from
`TauCeti.AffinoidSubdomain.isSeparatedFor_of_finite_cover` instead of from gluing along the
restricted standard cover.

## Main results

* `TauCeti.AffinoidSubdomain.isSheafFor_ofArrows_of_isRationalDomain`: the coordinate presheaf
  satisfies the sheaf condition for every finite cover of `Sp A` by rational domains.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §§8.2.1 and
  8.2.2.
* S. Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105, §4.3.
-/

public section

open CategoryTheory

namespace TauCeti.AffinoidSubdomain

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]

/-- **Gluing along finite rational covers.** Let `A` be an affinoid algebra and `U` a finite
family of affinoid subdomains of `Sp A` that are rational domains and cover `Sp A`. Then the
coordinate presheaf of affinoid subdomains, as a presheaf of types, satisfies the sheaf condition
for `U`: sections on the `U i` that agree on overlaps glue uniquely to an element of `A`. -/
theorem isSheafFor_ofArrows_of_isRationalDomain {ι : Type*} [Finite ι]
    (U : ι → AffinoidSubdomain K A) (hU : ∀ i, IsRationalDomain K (U i : Set (MaximalSpectrum A)))
    (hcov : ∀ x, ∃ i, x ∈ U i) :
    (Presieve.ofArrows U fun _ ↦ homOfLE le_top).IsSheafFor (presheaf ⋙ forget (CommAlgCat K)) := by
  obtain ⟨T, hspan, hTU⟩ := hA.out.exists_span_eq_top_forall_subset_of_isRationalDomain hU
    (Set.iUnion_eq_univ_iff.mpr hcov)
  refine isSheafFor_ofArrows_of_refinement U (standardCover K hspan)
    (fun _ ↦ le_top) (fun _ ↦ le_top) (fun x _ ↦ exists_mem_standardCover hspan x) ?_
    (isSheafFor_ofArrows_of_span_eq_top hspan _ (mem_standardCover_iff hspan))
  intro t
  obtain ⟨i, hi⟩ := hTU t t.property
  exact ⟨i, fun x hx ↦ hi ((mem_standardCover_iff hspan t x).mp hx)⟩

end TauCeti.AffinoidSubdomain
