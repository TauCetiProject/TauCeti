/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap

/-!
# Inverse images of Hopf ideals along a quotient morphism

The quotient morphism `H ⟶ H ⧸ I` is surjective, so every Hopf ideal `J` of `H ⧸ I` has an
inverse image `HopfIdeal.comapOfSurjective J` in `H`. This file records the resulting reflection
principle: `J` is zero as soon as that inverse image is no larger than the Hopf ideal `I`
quotiented by. It also describes the inverse image `J.comap f` along a morphism `f` whose composite
with the quotient by `J` is surjective.

Contravariantly, a closed subgroup scheme of a quotient group scheme is the whole quotient
exactly when its preimage in the ambient group scheme is everything; the statement below is the
form in which rigidity arguments use it, turning "the preimage is small" into "the ideal is
trivial".

## Main declarations

* `TauCeti.CommHopfAlgCat.le_comapOfSurjective_mkQuotient`: the inverse image of a Hopf ideal of
  `H ⧸ I` contains `I`.
* `TauCeti.CommHopfAlgCat.eq_bot_of_comapOfSurjective_le`: a Hopf ideal of `H ⧸ I` whose
  inverse image along the quotient morphism lies inside `I` is zero.
* `TauCeti.CommHopfAlgCat.kerOfSurjective_comp_mkQuotient`: the Hopf ideal of the image of a closed
  subgroup on which a homomorphism is a closed immersion.
* `TauCeti.CommHopfAlgCat.ker_comp_mkQuotient`: over a field, the Hopf ideal of the image of a
  closed subgroup is the inverse image of its Hopf ideal.

## References

This is the Hopf-ideal form of the usual correspondence between ideals of a quotient and ideals of
the ambient object containing the one quotiented by; see Waterhouse, *Introduction to Affine Group
Schemes*, §16.
-/

public section

open CategoryTheory
open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

namespace TauCeti

universe u v

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

/-- The inverse image in `H` of a Hopf ideal of `H ⧸ I` contains `I`: contravariantly, a
closed subgroup of `Spec (H ⧸ I)`, regarded as a closed subgroup of `Spec H`, is contained in
`Spec (H ⧸ I)`. -/
theorem le_comapOfSurjective_mkQuotient {I : HopfIdeal R H} (J : HopfIdeal R (quotient H I)) :
    I ≤ J.comapOfSurjective (mkQuotient H I).hom (mkQuotient_surjective H I) := fun x hx ↦ by
  rw [HopfIdeal.mem_comapOfSurjective, (mkQuotient_eq_zero_iff H I x).mpr hx]
  exact zero_mem J

/-- A Hopf ideal of a quotient whose preimage lies back inside the ideal quotiented by is zero.

This is the reflection principle behind the rigidity statements for generated closed subgroup
schemes: it turns "the preimage is small" into "the ideal is trivial". -/
theorem eq_bot_of_comapOfSurjective_le {I : HopfIdeal R H} (J : HopfIdeal R (quotient H I))
    (hJ : HopfIdeal.comapOfSurjective J (mkQuotient H I).hom (mkQuotient_surjective H I) ≤ I) :
    J = ⊥ := by
  refine le_bot_iff.1
    ((HopfIdeal.comapOfSurjective_le_comapOfSurjective_iff _
      (mkQuotient_surjective H I)).mp ?_)
  rw [HopfIdeal.comapOfSurjective_bot]
  intro x hx
  rw [HopfIdeal.mem_kerOfSurjective]
  exact (mkQuotient_eq_zero_iff H I x).2 (hJ hx)

/-- If the restriction of a homomorphism to the closed subgroup cut out by `J` is a
closed immersion, the Hopf ideal of its image is the inverse image of `J`. We assume the
quotient algebras are flat so that the inverse image is defined as a Hopf ideal. -/
theorem kerOfSurjective_comp_mkQuotient {k : Type u} [CommRing k]
    {H K : _root_.CommHopfAlgCat.{v} k} (f : H ⟶ K) (J : HopfIdeal k K)
    [Module.Flat k (K ⧸ J.toIdeal)]
    [Module.Flat k (H ⧸ Ideal.comap (f.hom : H →+* K) J.toIdeal)]
    (hJ : Function.Surjective (f ≫ mkQuotient K J).hom) :
    HopfIdeal.kerOfSurjective (f ≫ mkQuotient K J).hom hJ = J.comap f.hom := by
  ext x
  exact (HopfIdeal.mem_kerOfSurjective _ hJ).trans
    ((mkQuotient_eq_zero_iff K J _).trans HopfIdeal.mem_comap.symm)

/-- Over a field, the Hopf ideal of the scheme-theoretic image of the closed subgroup cut out by
`J` under a homomorphism `f` is the inverse image of `J`. -/
theorem ker_comp_mkQuotient {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k}
    (f : H ⟶ K) (J : HopfIdeal k K) :
    HopfIdeal.ker (f ≫ mkQuotient K J).hom = J.comap f.hom := by
  simp only [_root_.CommHopfAlgCat.hom_comp, HopfIdeal.ker_comp, hom_mkQuotient,
    HopfIdeal.ker_mkBialgHom]

end CommHopfAlgCat

end TauCeti
