/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient

/-!
# Recognizing maximal tori by homomorphisms

The image of a torus under a homomorphism of affine groups over a field is a torus. Hence a torus
`T` of `G` is maximal as soon as homomorphisms `G → G i` are known, with maximal tori `T i`, such
that the image of `T` in `G i` contains `T i`, and `T` contains the intersection of the inverse
images of the `T i`. For the projections of a finite product to its factors, this shows that a
product of maximal tori is a maximal torus.

## Main results

* `TauCeti.HopfIdeal.isMaximalTorus_of_comap_le_of_le_iSup_map`: the criterion.

## References

* J. S. Milne, *Algebraic Groups* (2017), §17.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

/-- **A criterion for maximal tori by homomorphisms to groups with known maximal tori.** Let
`G → G i` be homomorphisms of affine groups over a field with coordinate maps `f i`, let `I i` cut
out a maximal torus `T i` of `G i`, and let `J` cut out a torus `T` of `G`. If the image of `T` in
every `G i` contains `T i`, and `T` contains the intersection of the inverse images of the `T i`,
then `T` is a maximal torus. -/
theorem isMaximalTorus_of_comap_le_of_le_iSup_map {k : Type u} [Field k] {ι : Type*}
    {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    {K : ι → _root_.CommHopfAlgCat.{u} k} [∀ i, Algebra.FiniteType k (K i)]
    (f : ∀ i, K i ⟶ H) {I : ∀ i, HopfIdeal k (K i)} (hI : ∀ i, IsMaximalTorus k (K i) (I i))
    {J : HopfIdeal k H}
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ J))
    (hcomap : ∀ i, J.comap (f i).hom ≤ I i) (hsup : J ≤ ⨆ i, (I i).map (f i).hom) :
    IsMaximalTorus k H J := by
  rw [isMaximalTorus_iff]
  refine ⟨hJ, fun L hL hLJ ↦ hsup.trans (sSup_le (Set.forall_mem_range.2 fun i ↦ ?_))⟩
  suffices h : I i ≤ L.comap (f i).hom from map_le_iff.2 fun x hx ↦ mem_comap.1 (h hx)
  -- The image of the larger torus in `G i` is a torus containing `T i`.
  refine ((isMaximalTorus_iff _ _ _).mp (hI i)).2 _ ?_ ((comap_mono _ hLJ).trans (hcomap i))
  rw [← CommHopfAlgCat.ker_comp_mkQuotient]
  exact hL.of_injective
    (ObjectProperty.homMk (CommHopfAlgCat.imageι (f i ≫ CommHopfAlgCat.mkQuotient H L)))
    (CommHopfAlgCat.imageι_injective _)
end TauCeti.HopfIdeal
