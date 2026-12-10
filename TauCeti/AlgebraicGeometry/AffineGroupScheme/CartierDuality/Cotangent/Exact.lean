/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Cotangent
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent

/-!
# Invariant differentials of an exact sequence of finite locally free groups

Let `1 → H' → H → H'' → 1` be a short exact sequence of finite locally free commutative group
schemes over `Spec R`, that is, `H → H''` is faithfully flat and `H' → H` identifies `H'` with
its scheme-theoretic kernel (`TauCeti.CommHopfAlgCat.IsShortExact` on coordinate Hopf algebras).
Then the conormal modules `ω = cotangentSpaceFunctor R` form a right exact sequence

`ω_{H''} → ω_H → ω_{H'} → 0`.

Only `H' = ker(H → H'')` is used, not the faithful flatness of `H → H''`. The first map is not
injective in general, so this is not a short exact sequence of modules: over `𝔽_p`, for
`1 → μ_p → μ_{p²} → μ_p → 1` the map `ω_{μ_p} → ω_{μ_{p²}}` is zero, although `ω_{μ_p} ≅ 𝔽_p`.

Right exactness relates the degrees `deg H`, `deg H'` and `deg H''` of Fargues's theory
(`AddValuation.groupSchemeDegree`), the valuations of the zeroth Fitting ideals of these conormal
modules.

## Main results

* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.exact_cotangentSpaceFunctor_map`: exactness
  of `ω_{H''} → ω_H → ω_{H'}`.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cotangentSpaceFunctor_map_surjective`:
  surjectivity of `ω_H → ω_{H'}` for a closed immersion `H' → H`.

## References

* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), 1–39, §2.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

variable {R : Type u} [CommRing R]
  {H' H H'' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}

/-- **Invariant differentials of an exact sequence.** If `i : H' ⟶ H` and `π : H ⟶ H''` form a
short exact sequence `1 → H' → H → H'' → 1` of finite locally free commutative groups over
`Spec R`, then `ω_{H''} → ω_H → ω_{H'}` is exact. Together with
`cotangentSpaceFunctor_map_surjective` this is the right exact sequence
`ω_{H''} → ω_H → ω_{H'} → 0`. Faithful flatness of `π` is not used; the general form is
`TauCeti.Bialgebra.exact_cotangentSpaceMap`. -/
theorem exact_cotangentSpaceFunctor_map {i : H' ⟶ H} {π : H ⟶ H''}
    (h : CommHopfAlgCat.IsShortExact
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map π.op).hom
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map i.op).hom) :
    Function.Exact ((cotangentSpaceFunctor R).map π.op).hom
      ((cotangentSpaceFunctor R).map i.op).hom :=
  -- The conormal maps are `Bialgebra.cotangentSpaceMap` of the coordinate maps by definition
  -- (`cotangentSpaceFunctor_map`, whose object identifications are `rfl`).
  h.exact_cotangentSpaceMap

/-- A closed immersion `i : H' ⟶ H` of finite locally free commutative groups over `Spec R`,
one whose coordinate map is surjective, induces a surjection `ω_H → ω_{H'}` of conormal
modules. -/
theorem cotangentSpaceFunctor_map_surjective {i : H' ⟶ H}
    (hi : Function.Surjective
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map i.op).hom.hom) :
    Function.Surjective ((cotangentSpaceFunctor R).map i.op).hom :=
  -- As above, the conormal map is `Bialgebra.cotangentSpaceMap` of the coordinate map.
  Bialgebra.cotangentSpaceMap_surjective hi

end TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
