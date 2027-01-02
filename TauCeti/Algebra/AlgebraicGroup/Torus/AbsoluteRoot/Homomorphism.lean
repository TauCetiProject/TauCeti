/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.WeightSpace

/-!
# Absolute roots and Weyl groups along a homomorphism

Let `G → G'` be a homomorphism of affine groups of finite type over a field `k`, and let `T` and `S`
be tori of `G` and `G'` such that `G → G'` maps `T` to `S`. In Hopf coordinates it is a morphism
`f : O(G') ⟶ O(G)`, and the tori are cut out by Hopf ideals `I` and `J` with `J.map f ≤ I`. Suppose
that the pullback of characters `X^*(S) → X^*(T)` over the algebraic closure is injective, as it is
when `T → S` is surjective. This file compares the absolute roots and the absolute Weyl groups of
the two pairs.

* An automorphism of `X^*(S)` which is the restriction of an element of the absolute Weyl group
  of `T` belongs to the absolute Weyl group of `S`: the image of a point of `G` which normalizes `T`
  acts on `S` in the same way.
* If `G → G'` is surjective with smooth central kernel, then the absolute roots of `T` are the
  pullbacks of those of `S`: the Lie algebra of `G` is an extension of that of `G'` by a vector
  space on which `T` acts trivially.

For a maximal torus `T` of a reductive group `G` and the quotient `G'` by a central torus, this says
that `G` and `G'` have the same roots, and that an element of the Weyl group of `T` which restricts
to `X^*(S)` gives an element of the Weyl group of `S`. The converse for Weyl groups is not proved
here.

## Main results

* `TauCeti.HopfIdeal.mem_absoluteWeylGroup_of_comp_eq`: the comparison of the absolute Weyl groups.
* `TauCeti.HopfIdeal.image_absoluteRoots_of_isShortExact`: the comparison of the absolute roots.

The pullback of characters is injective if `G → G'` is faithfully flat and `T` is the inverse image
of `S` (`TauCeti.CommHopfAlgCat.geometricCharacterMap_quotientMap_injective`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
* T. A. Springer, *Linear Algebraic Groups* (1998), §7.4 and §9.6.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

namespace HopfIdeal

variable {H K : FiniteTypeCommHopfAlgCat.{u, u} k} {f : H ⟶ K} {J : HopfIdeal k H.obj}
  {I : HopfIdeal k K.obj}
  (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
  (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K I))
  (hJI : J.map f.hom.hom ≤ I)
  (hinj : Function.Injective (CommHopfAlgCat.geometricCharacterMap
    (CommHopfAlgCat.quotientMap J I f.hom hJI)))

/-- **The restriction of functions to the torus is compatible with `f`.** Over the algebraic closure
`f` carries the restriction to `S` to the restriction to `T`, through the pullback of characters
along `T → S`. -/
theorem characterRestriction_comp_baseChangeMap :
    ((CommHopfAlgCat.mkQuotient K.obj I).hom.characterRestriction
        (hI.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top).comp
        (CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k) f.hom).hom =
      (MonoidAlgebra.mapDomainBialgHom (AlgebraicClosure k) (CommHopfAlgCat.geometricCharacterMap
        (CommHopfAlgCat.quotientMap J I f.hom hJI))).comp
        ((CommHopfAlgCat.mkQuotient H.obj J).hom.characterRestriction
          (hJ.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top) := by
  -- The base change of the commuting square `T → G → G'` and `T → S → G'`.
  have h : CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k) f.hom ≫
        CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient K.obj I) =
      CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj J) ≫
        CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.quotientMap J I f.hom hJI) := by
    rw [← CommHopfAlgCat.baseChangeMap_comp, ← CommHopfAlgCat.baseChangeMap_comp,
      CommHopfAlgCat.mkQuotient_comp_quotientMap]
  rw [CommHopfAlgCat.geometricCharacterMap_eq_mapGroupLike]
  refine BialgHom.characterRestriction_comp _ _ _ ?_
  simpa only [_root_.CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_baseChangeMap] using
    congrArg _root_.CommHopfAlgCat.Hom.hom h

include hinj in
/-- **Compatible automorphisms of the characters and the absolute Weyl groups.** Suppose that the
pullback `X^*(S) → X^*(T)` is injective and carries the automorphism `w` to `w'`. If `w'` belongs to
the absolute Weyl group of `T`, then `w` belongs to that of `S`. -/
theorem mem_absoluteWeylGroup_of_comp_eq
    {w : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj J))}
    {w' : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient K.obj I))}
    (hw' : w' ∈ I.absoluteWeylGroup hI)
    (h : ∀ χ,
      CommHopfAlgCat.geometricCharacterMap (CommHopfAlgCat.quotientMap J I f.hom hJI) (w χ) =
        w' (CommHopfAlgCat.geometricCharacterMap (CommHopfAlgCat.quotientMap J I f.hom hJI) χ)) :
    w ∈ J.absoluteWeylGroup hJ := by
  rw [absoluteWeylGroup_def, BialgHom.mem_weylGroup_iff_exists_conjugatesBy] at hw' ⊢
  obtain ⟨g, hg⟩ := hw'
  have := hg.comp (CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k) f.hom).hom
  rw [characterRestriction_comp_baseChangeMap hJ hI hJI] at this
  exact ⟨_, (BialgHom.conjugatesBy_mapDomainBialgHom_comp_iff hinj (MonoidHom.ext h)).1 this⟩

include hinj in
/-- **The pullback of characters maps the absolute roots onto the absolute roots.** Suppose that
`Spec K → Spec H` is part of a short exact sequence `1 → N → Spec K → Spec H → 1` with `N` smooth
and central, and that the pullback `X^*(S) → X^*(T)` is injective. Then it maps the absolute roots
of `S` onto those of `T`. -/
theorem image_absoluteRoots_of_isShortExact {N : _root_.CommHopfAlgCat.{u} k} {i : K.obj ⟶ N}
    (h : CommHopfAlgCat.IsShortExact f.hom i) [Algebra.Smooth k N]
    (hc : (CommHopfAlgCat.kernelHopfIdeal f.hom).IsCentral) :
    CommHopfAlgCat.additiveCharacterMap (CommHopfAlgCat.quotientMap J I f.hom hJI) ''
      J.absoluteRoots hJ = I.absoluteRoots hI := by
  ext χ
  have hK := h.baseChange (AlgebraicClosure k)
  have hcK : (CommHopfAlgCat.kernelHopfIdeal
      (CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k) f.hom)).IsCentral := by
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal]
    exact CommHopfAlgCat.isCentral_baseChangeHopfIdeal hc
  rw [mem_absoluteRoots_iff, ← hK.nontrivialAdjointWeights_comp hcK,
    characterRestriction_comp_baseChangeMap hJ hI hJI,
    Derivation.mem_nontrivialAdjointWeights_mapDomainBialgHom_comp_iff_of_injective hinj]
  constructor
  · rintro ⟨χ, hχ, rfl⟩
    exact ⟨χ.toMul, (J.mem_absoluteRoots_iff hJ).mp hχ,
      (CommHopfAlgCat.toMul_additiveCharacterMap _ χ).symm⟩
  · rintro ⟨χ, hχ, h⟩
    exact ⟨.ofMul χ, (J.mem_absoluteRoots_iff hJ).mpr hχ, Additive.toMul.injective <| by
      rw [CommHopfAlgCat.toMul_additiveCharacterMap, toMul_ofMul, h]⟩

end HopfIdeal

end TauCeti
