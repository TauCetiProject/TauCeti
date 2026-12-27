/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.Recognition
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.RingTheory.Localization.Away.LinearMap

/-!
# Integral models of `SL₂` recognized on their special fibre

Let `R` be a commutative ring, `π` a nonzerodivisor of `R` and `R → K` a map to a field with kernel
`(π)`; for instance `R = ℤ_ℓ`, `π = ℓ` and `K` an algebraic closure of `𝔽_ℓ`. Let `G` be a flat
affine group over `R` with a morphism `G → SL₂`, given on coordinate rings by `q : O(SL₂) → B`. If
the morphism is an isomorphism after inverting `π` and maps the special fibre `G_K` onto `SL₂`, then
it is an isomorphism. The representations of `G_K` can show that it maps onto `SL₂`, by
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.Recognition`.

This is the group-theoretic part of the identification of the dual group of `PGL₂` with `SL₂` over
`ℤ_ℓ` by Fargues and Scholze. Neither finite generation of `B` over `R`
nor smoothness of `G` is assumed.

## Main declarations

* `TauCeti.SpecialLinear.bijective_of_injective_baseChangeHom`: a morphism from a flat affine group
  to `SLₙ` is an isomorphism if it is one after inverting `π` and maps the special fibre onto `SLₙ`.
* `TauCeti.SpecialLinear.bijective_of_highestWeight`: for `SL₂`, the condition on the special fibre
  is replaced by conditions on the representations of a group mapping to it.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VI.11.1 and Lemmas VI.11.2 and VI.11.3, pp. 235–237.
-/

public section

open CategoryTheory Function
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.SpecialLinear

universe u v w t

variable {R : Type u} [CommRing R] {π : R} {B : Type v} [Ring B] [Bialgebra R B] [Module.Flat R B]

/-- **A morphism to `SLₙ` which is an isomorphism generically and surjective on the special fibre.**
Let `π` be a nonzerodivisor of `R` and `R → K` a ring map with kernel `(π)`. Let `q` be the map on
coordinate rings of a morphism from a flat affine group to `SLₙ` over `R`. If `q` is bijective after
inverting `π` and injective after base change to `K`, then `q` is bijective. -/
theorem bijective_of_injective_baseChangeHom {n : ℕ} {q : coordinateHopfAlgebra R n →ₐc[R] B}
    (hπ : π ∈ nonZeroDivisors R) (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.Away π A]
    (hA : Bijective ((q : coordinateHopfAlgebra R n →ₗ[R] B).lTensor A))
    (K : Type (max u w)) [CommRing K] [Algebra R K]
    (hK : RingHom.ker (algebraMap R K) = Ideal.span {π}) (hq : Injective (baseChangeHom K q)) :
    Bijective q :=
  LinearMap.bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away_of_flat A hπ
    (LinearMap.injective_lTensor_quotient_of_injective_lTensor K hK
      ((baseChangeHom_injective_iff K q).mp hq)) hA

-- The universes of `baseChangeHom` are explicit: `K : Type (max u w)` does not determine `w`.
/-- **Integral recognition of `SL₂` by highest weights on the special fibre.** Let `π` be a
nonzerodivisor of `R` and `R → K` a map to a field with kernel `(π)`. Let `G` be a flat affine group
over `R` with a morphism to `SL₂` which is an isomorphism after inverting `π`; on coordinate rings
the morphism is `q`. Let `H` be an affine group over `K` with a morphism to the special fibre `G_K`,
given by `r`; for instance `H = G_K`. Let `χ` be a cocharacter of `H` which the composite
`H → G_K → SL₂` takes to `t ↦ diag(t, t⁻¹)`. Suppose that

* every simple representation of `H` has a weight `n ≥ 0`;
* two simple representations of `H` of highest weight `0` are isomorphic;
* if `2 = 0` in `K`, then in every even tensor power of the standard representation the dimension of
  the `H`-invariants is at most the dimension of the `SL₂`-invariants over a domain `F` of
  characteristic zero.

Then the morphism `G → SL₂` is an isomorphism. -/
theorem bijective_of_highestWeight {q : coordinateHopfAlgebra R 2 →ₐc[R] B}
    (hπ : π ∈ nonZeroDivisors R) (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.Away π A]
    (hA : Bijective ((q : coordinateHopfAlgebra R 2 →ₗ[R] B).lTensor A))
    {K : Type (max u w)} [Field K] [Algebra R K]
    (hK : RingHom.ker (algebraMap R K) = Ideal.span {π})
    {H : Type t} [CommRing H] [HopfAlgebra K H] (r : K ⊗[R] B →ₐc[K] H) (χ : H →ₐc[K] K[T;T⁻¹])
    (hχ : χ.comp (r.comp (baseChangeHom.{u, w, v} K q)) = simpleCorootCocharacter 1 K 0)
    (hpos : ∀ (L : FGComoduleCat.{max u w, t, max u w} K H) [IsSimpleOrder (Subcomodule K H L)],
      ∃ n : ℕ, χ.cocharacterWeightSpace L n ≠ ⊥)
    (hsep : ∀ (L L' : FGComoduleCat.{max u w, t, max u w} K H)
      [IsSimpleOrder (Subcomodule K H L)] [IsSimpleOrder (Subcomodule K H L')],
        IsGreatest {m : ℤ | χ.cocharacterWeightSpace L m ≠ ⊥} 0 →
        IsGreatest {m : ℤ | χ.cocharacterWeightSpace L' m ≠ ⊥} 0 →
          ∃ f : Comodule.Hom K H L L', Bijective f)
    (F : Type*) [CommRing F] [IsDomain F] [CharZero F]
    (hF : (2 : K) = 0 → ∀ n, Even n →
      Module.finrank K (Comodule.fixedSubcomodule K H
          ((FGComoduleCat.corestrict.{max u w, max u w, t, max u w}
            (r.comp (baseChangeHom.{u, w, v} K q)).toCoalgHom).obj
              (standardTensorPow K 2 n))).toSubmodule ≤
        Module.finrank F (Comodule.fixedSubcomodule F (coordinateHopfAlgebra F 2)
          (standardTensorPow F 2 n)).toSubmodule) : Bijective q := by
  have h := injective_of_highestWeight χ hχ hpos hsep F hF
  rw [BialgHom.coe_comp] at h
  exact bijective_of_injective_baseChangeHom hπ A hA K hK h.of_comp

end TauCeti.SpecialLinear
