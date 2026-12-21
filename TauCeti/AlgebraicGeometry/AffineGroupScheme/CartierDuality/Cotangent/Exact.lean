/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Cotangent
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Unramified
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent.Etale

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
When `H'` is étale the first map is injective, so `0 → ω_{H''} → ω_H → ω_{H'} → 0` is exact, with
`ω_{H'} = 0`.

## Main results

* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.exact_cotangentSpaceFunctor_map`: exactness
  of `ω_{H''} → ω_H → ω_{H'}`.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cotangentSpaceFunctor_map_surjective`:
  surjectivity of `ω_H → ω_{H'}` for a closed immersion `H' → H`.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.injective_cotangentSpaceFunctor_map_of_etale`:
  injectivity of `ω_{H''} → ω_H` when `H'` is étale.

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
      ((cotangentSpaceFunctor R).map i.op).hom := by
  rw [cotangentSpaceFunctor_map_hom, cotangentSpaceFunctor_map_hom]
  exact h.exact_cotangentSpaceMap

/-- A closed immersion `i : H' ⟶ H` of finite locally free commutative groups over `Spec R`,
one whose coordinate map is surjective, induces a surjection `ω_H → ω_{H'}` of conormal
modules. -/
theorem cotangentSpaceFunctor_map_surjective {i : H' ⟶ H}
    (hi : Function.Surjective
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map i.op).hom.hom) :
    Function.Surjective ((cotangentSpaceFunctor R).map i.op).hom := by
  rw [cotangentSpaceFunctor_map_hom]
  exact Bialgebra.cotangentSpaceMap_surjective hi

/-- **Left exactness of the conormal sequence for an étale kernel.** If `i : H' ⟶ H` and
`π : H ⟶ H''` form a short exact sequence `1 → H' → H → H'' → 1` of finite locally free
commutative groups over `Spec R` with `H'` étale, then `ω_{H''} → ω_H` is injective. -/
theorem injective_cotangentSpaceFunctor_map_of_etale {i : H' ⟶ H} {π : H ⟶ H''}
    (h : CommHopfAlgCat.IsShortExact
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map π.op).hom
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map i.op).hom)
    (hH' : AlgebraicGeometry.Etale H'.obj.obj.X.hom) :
    Function.Injective ((cotangentSpaceFunctor R).map π.op).hom := by
  let A := coordinateHopfAlgebra R H'
  -- An étale `H'` has vanishing conormal module, so its coordinate algebra is étale over `R`.
  have : Subsingleton (Bialgebra.CotangentSpace R A) :=
    (ModuleCat.isZero_iff_subsingleton).1 ((etale_iff_isZero_cotangentSpaceFunctor_obj H').1 hH')
  have : Algebra.FormallyUnramified R A :=
    (HopfAlgebra.formallyUnramified_iff_subsingleton_cotangentSpace R A).2 this
  have : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
  have : Algebra.Etale R A := Algebra.Etale.of_formallyUnramified_of_flat
  rw [cotangentSpaceFunctor_map_hom]
  exact h.injective_cotangentSpaceMap_of_smooth

end TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
