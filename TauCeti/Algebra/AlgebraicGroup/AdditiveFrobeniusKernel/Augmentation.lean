/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent

/-!
# The augmentation ideal of the Frobenius kernel `αₚ`

Over a commutative ring `R` of prime characteristic `p`, the Frobenius kernel `αₚ` of the
additive group `𝔾ₐ` has coordinate ring `R[x] / (xᵖ)`. The ideal `(xᵖ)` is the `p`-th power of
the augmentation ideal `(x)` of `R[x]`, so `αₚ` is the infinitesimal neighbourhood of order
`p - 1` of the identity of `𝔾ₐ`, and the `p`-th power of its own augmentation ideal vanishes.

## Main results

* `TauCeti.AlphaP.hopfIdeal_toIdeal_eq_augmentationIdeal_pow`: the ideal of `αₚ` in `𝔾ₐ` is the
  `p`-th power of the augmentation ideal.
* `TauCeti.AlphaP.augmentationIdeal_pow_eq_bot`, `TauCeti.AlphaP.isNilpotent_augmentation`: `αₚ` is
  infinitesimal.
-/

public section

namespace TauCeti

namespace AlphaP

universe u

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- **The ideal of `αₚ` in `𝔾ₐ` is the `p`-th power of the augmentation ideal**: `αₚ` is the
infinitesimal neighbourhood of order `p - 1` of the identity of `𝔾ₐ`. -/
theorem hopfIdeal_toIdeal_eq_augmentationIdeal_pow :
    (hopfIdeal (R := R) p).toIdeal =
      Bialgebra.AugmentationIdeal R (SymmetricAlgebra R R) ^ p := by
  rw [hopfIdeal_toIdeal, ← Ideal.span_singleton_pow,
    ← TauCeti.SymmetricAlgebra.augmentation_toIdeal_eq_span_singleton_ι_one,
    HopfIdeal.augmentation_toIdeal]

/-- **The Frobenius kernel `αₚ` is infinitesimal**: the `p`-th power of the augmentation ideal
of its coordinate ring vanishes. -/
theorem augmentationIdeal_pow_eq_bot :
    Bialgebra.AugmentationIdeal R (CoordinateRing (R := R) p) ^ p = ⊥ := by
  rw [← BialgHom.map_augmentationIdeal_of_surjective
      (Bialgebra.Quotient.mkBialgHom_surjective (R := R) (hopfIdeal (R := R) p).toIdeal),
    ← Ideal.map_pow, ← hopfIdeal_toIdeal_eq_augmentationIdeal_pow]
  exact Ideal.map_quotient_self _

/-- The augmentation Hopf ideal of the coordinate ring of `αₚ` is nilpotent. -/
theorem isNilpotent_augmentation :
    IsNilpotent (HopfIdeal.augmentation R (CoordinateRing (R := R) p)).toIdeal :=
  ⟨p, by rw [HopfIdeal.augmentation_toIdeal]; exact augmentationIdeal_pow_eq_bot p⟩

end AlphaP

end TauCeti
