/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.BaseChange
public import TauCeti.RingTheory.Henselian.FiniteEtale

/-!
# Finite étale schemes over henselian pairs

For a henselian pair `(R, I)`, pullback along `Spec (R ⧸ I) ⟶ Spec R` is an equivalence between
finite étale schemes over `Spec R` and finite étale schemes over `Spec (R ⧸ I)`. The result concerns
the actual pullback functor on schemes, not a transported functor defined by choosing coordinate
algebras. In particular it supplies geometric lifts of covers of a hypersurface section, including
sections of complete local schemes.

This is the equivalence `CommAlgCat.FiniteEtale.isEquivalence_baseChange_quotient` of finite étale
algebras, transported along the affine anti-equivalence `TauCeti.FiniteEtaleScheme.spec` by
`TauCeti.FiniteEtaleScheme.isEquivalence_pullback_of_isEquivalence_baseChange`.

## References

* The Stacks Project, Lemma 15.13.2 (09ZL), finite étale algebras over a henselian pair.
* The Stacks Project, Lemma 58.20.7 (0BLM), lifting the cover of the hypersurface section.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

/-- **Finite étale schemes over a henselian pair.** Let `R → S` be a surjective ring homomorphism
whose kernel makes `R` a henselian pair. Then pullback along `Spec S ⟶ Spec R` is an equivalence
between the finite étale schemes over `Spec R` and those over `Spec S`. No Noetherianity, locality
or completeness assumption is required. -/
theorem isEquivalence_pullback_of_surjective {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (hsurj : Function.Surjective (algebraMap R S))
    [HenselianRing R (RingHom.ker (algebraMap R S))] :
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).IsEquivalence :=
  have := CommAlgCat.FiniteEtale.isEquivalence_baseChange_of_surjective hsurj
  isEquivalence_pullback_of_isEquivalence_baseChange R S

/-- For a henselian pair `(R, I)`, pullback along `Spec (R ⧸ I) ⟶ Spec R` is an equivalence between
the finite étale schemes over `Spec R` and those over `Spec (R ⧸ I)`. In particular every finite
étale scheme over `Spec (R ⧸ I)` lifts to `Spec R`. -/
@[stacks 09ZL "in terms of finite étale schemes"]
instance isEquivalence_pullback_quotient (R : Type u) [CommRing R] (I : Ideal R)
    [HenselianRing R I] :
    (pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).IsEquivalence :=
  isEquivalence_pullback_of_isEquivalence_baseChange R (R ⧸ I)

end TauCeti.FiniteEtaleScheme
