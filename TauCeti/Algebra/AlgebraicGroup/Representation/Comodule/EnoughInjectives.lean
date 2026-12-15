/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives

/-!
# Enough injectives for point representations

Let `H` be a commutative Hopf algebra over a commutative ring `R`, flat as an `R`-module, and let
`G` be the affine group it represents. The abelian category of natural point representations of
`G` has enough injectives: every representation embeds in an injective one. This is transported
from comodules along the equivalence between representations and comodules, where an injective
presentation of the underlying module lifts through the cofree comodule functor. No finiteness
condition is imposed on the representations.

Enough injectives is what makes the right derived functors of a left exact functor on
representations, such as the invariants, computable from injective resolutions.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §3.9.
-/

public section

open CategoryTheory

namespace TauCeti.PointRepresentationCat

universe u v w

variable (R : Type u) [CommRing R] (H : Type v) [CommRing H] [HopfAlgebra R H] [Module.Flat R H]

/-- Point representations of a flat affine group have enough injectives, as comodules do. -/
instance : EnoughInjectives (PointRepresentationCat.{u, v, max u v w} R H) :=
  EnoughInjectives.of_equivalence (toComodule R H)

end TauCeti.PointRepresentationCat
