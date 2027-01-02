/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange

/-!
# The Weyl group of a split maximal torus under base change

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
and let `S` be a commutative `R`-algebra, both with connected spectrum. The characters of `T` and of
its base change `T_S` are the same lattice `ℤ^r`. A point of `G` over `R` normalizing `T` gives a
point over `S` normalizing `T_S` with the same action on the characters, so the Weyl group of `T` is
contained in that of `T_S`. The inclusion can be strict, because `G` can have more normalizing
points over `S`.

## Main results

* `TauCeti.SplitMaximalTorus.weylGroup_le_weylGroup_baseChange`: the inclusion of Weyl groups.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] {r : ℕ}

/-- **The Weyl group of a split maximal torus can only grow under base change**: an automorphism of
the characters induced by a point over `R` normalizing the torus is also induced by a point over
`S`. -/
theorem weylGroup_le_weylGroup_baseChange (T : SplitMaximalTorus R H r) (S : Type u) [CommRing S]
    [Algebra R S] [ConnectedSpace (PrimeSpectrum S)] :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤
      BialgHom.weylGroup (T.baseChange S).coordinateMap.hom (T.baseChange S).surjective :=
  fun _ hw ↦ BialgHom.mem_weylGroup_of_baseChange T.surjective _
    (T.baseChange_coordinateMap_hom_one_tmul S) hw

end TauCeti.SplitMaximalTorus
