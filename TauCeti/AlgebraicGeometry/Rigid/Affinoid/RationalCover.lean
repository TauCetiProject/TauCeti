/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Separated
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.StandardCover
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Subdomain
public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Refinement

import TauCeti.CategoryTheory.Sites.IsSheafFor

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
standard rational covers (`TauCeti.AffinoidSubdomain.isSheafFor_ofArrows_of_span_eq_top`) and
separatedness for finite affinoid covers
(`TauCeti.AffinoidSubdomain.isSeparatedFor_of_finite_cover`).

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

/- For a finite `T ⊆ A` generating the unit ideal, the standard rational domains
`R(T/t) = {x | |t(x)| ≠ 0, |t'(x)| ≤ |t(x)| for t' ∈ T}` are affinoid subdomains covering
`Sp A`. -/
private theorem exists_standardCover {T : Finset A} (hspan : Ideal.span (T : Set A) = ⊤) :
    ∃ V : T → AffinoidSubdomain K A,
      (∀ t x, x ∈ V t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t) ∧
        ∀ x, ∃ t, x ∈ V t := by
  -- write `R(T/t)` as the rational domain `R(g/t)` for the enumeration `g` of `T`
  let g : Fin T.card → A := T.equivFin.symm.asEmbedding
  have hg : Set.range g = T := Equiv.asEmbedding_range _
  refine ⟨fun t ↦ rational hA.out (g := (t : A)) (f := g) <| by
    rw [hg, Set.insert_eq_of_mem (Finset.mem_coe.mpr t.property), hspan], fun t x ↦ ?_, fun x ↦ ?_⟩
  · rw [← SetLike.mem_coe, coe_rational, mem_rationalDomain]
    refine and_congr_right fun _ ↦ ⟨fun h t' ht' ↦ ?_, fun h j ↦ h _ (T.equivFin.symm j).property⟩
    obtain ⟨j, rfl⟩ : t' ∈ Set.range g := hg ▸ Finset.mem_coe.mpr ht'
    exact h j
  · have hx : x ∈ ⋃ j, rationalDomain K (g j) g := by
      rw [(hA.out.iUnion_rationalDomain_self_eq_univ_iff g).mpr (hg ▸ hspan)]
      exact Set.mem_univ x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact ⟨T.equivFin.symm j, by rwa [← SetLike.mem_coe, coe_rational]⟩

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
  obtain ⟨V, hV, hVcov⟩ := exists_standardCover (K := K) hspan
  -- the standard cover `V` glues and refines `U`, and on each `U i` its traces form a finite
  -- cover for which the presheaf is separated
  refine Presieve.isSheafFor_ofArrows_of_factorsThru _
    (fun i ↦ Presieve.ofArrows (fun t ↦ U i ⊓ V t) fun _ ↦ homOfLE inf_le_left)
    (fun i ↦ isSeparatedFor_of_finite_cover _ (fun _ ↦ inf_le_left)
      (fun x hx ↦ (hVcov x).imp fun _ ht ↦ (mem_inf _ _ x).mpr ⟨hx, ht⟩) _
      fun t ↦ Presieve.ofArrows.mk t)
    (isSheafFor_ofArrows_of_span_eq_top hspan V hV) ?_ fun i ↦ ?_
  · rintro _ _ ⟨t⟩
    obtain ⟨i, hi⟩ := hTU t t.property
    exact ⟨U i, homOfLE fun x hx ↦ hi ((hV t x).mp hx), _, Presieve.ofArrows.mk i,
      Subsingleton.elim _ _⟩
  · rintro _ _ ⟨t⟩
    exact ⟨V t, homOfLE inf_le_right, _, Presieve.ofArrows.mk t, Subsingleton.elim _ _⟩

end TauCeti.AffinoidSubdomain
