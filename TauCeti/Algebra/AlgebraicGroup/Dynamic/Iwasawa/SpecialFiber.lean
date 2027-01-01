/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Iwasawa.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SpecialFiber

/-!
# The Iwasawa decomposition and the special fibre

Let `R` be a henselian discrete valuation ring with finite residue field `κ` and fraction field `K`,
let `G` be a smooth affine group over `R` with connected fibres, and let `λ` be a cocharacter of
`G`. The Iwasawa decomposition `G(K) = G(R) P(λ)(K)`
(`TauCeti.Cocharacter.integralPoints_mul_parabolic_eq_univ`) assumes that `P(λ)` is a parabolic
subgroup of `G` over `R`. This holds if the special fibre of `P(λ)` is a parabolic subgroup of `G_κ`
(`TauCeti.Cocharacter.isParabolicOver_parabolicDefiningHopfIdeal_iff_residueField`), so the
decomposition needs only this condition on a group over a finite field
(`TauCeti.Cocharacter.integralPoints_mul_parabolic_eq_univ_of_isParabolic_residueField`).

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4.
-/

public section

open scoped Pointwise TensorProduct
open WithConv TauCeti TauCeti.Cocharacter IsLocalRing

universe u

namespace TauCeti.Cocharacter

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H] [Algebra.Smooth R H]

/-- **Iwasawa decomposition**, with a hypothesis on the special fibre only. Let `R` be a henselian
discrete valuation ring with finite residue field `κ` and fraction field `K`, let `G` be a smooth
affine group over `R` with connected fibres, and let `λ` be a cocharacter of `G` such that the
special fibre of `P(λ)` is a parabolic subgroup of `G_κ`. Then `G(K) = G(R) P(λ)(K)`. -/
theorem integralPoints_mul_parabolic_eq_univ_of_isParabolic_residueField
    [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R] [Finite (ResidueField R)]
    (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]
    [ConnectedSpace (PrimeSpectrum (ResidueField R ⊗[R] H))] {l : H →ₐc[R] LaurentPolynomial R}
    (hl : HopfIdeal.IsParabolic (ResidueField R) (.of _ (ResidueField R ⊗[R] H))
      (parabolicDefiningHopfIdeal (l.baseChangeCocharacter (ResidueField R)))) :
    (IntegralModel.integralPoints R K H : Set (WithConv (K ⊗[R] H →ₐ[K] K))) *
      (parabolic K (l.baseChangeCocharacter K) : Set (WithConv (K ⊗[R] H →ₐ[K] K))) =
        Set.univ :=
  integralPoints_mul_parabolic_eq_univ K
    ((isParabolicOver_parabolicDefiningHopfIdeal_iff_residueField K l).mpr hl)

end TauCeti.Cocharacter
