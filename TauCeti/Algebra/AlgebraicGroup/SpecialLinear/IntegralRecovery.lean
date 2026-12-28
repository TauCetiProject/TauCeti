/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Localization.Away.LinearMap

/-!
# Integral models of `SLₙ` recognized on their generic and special fibres

Let `R` be a commutative ring, `π` a nonzerodivisor of `R` and `R → K` a ring map with kernel `(π)`;
for instance `R = ℤ_ℓ`, `π = ℓ` and `K` an algebraic closure of `𝔽_ℓ`. Let `G` be a flat affine
group over `R` with a morphism `G → SLₙ`, given on coordinate rings by `q : O(SLₙ) → B`. If the
morphism is an isomorphism after inverting `π` and maps the special fibre `G_K` onto `SLₙ`, then it
is an isomorphism. Neither finite generation of `B` over `R` nor smoothness of `G` is assumed.

## Main declarations

* `TauCeti.SpecialLinear.bijective_of_injective_baseChangeHom`: a morphism from a flat affine group
  to `SLₙ` is an isomorphism if it is one after inverting `π` and maps the special fibre onto `SLₙ`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VI.11.1 and Lemma VI.11.3, pp. 235–237.
-/

public section

open Function
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u v w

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

end TauCeti.SpecialLinear
