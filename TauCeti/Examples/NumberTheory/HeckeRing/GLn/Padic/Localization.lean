/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Localization

/-!
# Checks for the central localization of the local Hecke ring of `GL_n`

The localization of the integral local Hecke ring `H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))` away from
the central coset `[K (p I) K]` is the rational local Hecke ring, and there the inverse of
`[K (p I) K]` is the coset `[K (p⁻¹ I) K]`, in every rank `n`: their product is `1`. In positive
rank `[K (p⁻¹ I) K]` is not integral (`HeckeRing.GLn.padicScalar_inv_notMem_padicIntEntries`); in
rank `0` both cosets are the identity. The check is over `ℤ`, a case of the localization over any
commutative coefficient semiring.
-/

public section

namespace TauCeti.Examples.PadicLocalization

open HeckeRing.GLn

variable (n p : ℕ) [Fact p.Prime]

attribute [local instance] commSemiringPadicIntegralHeckeRing commSemiringPadicRationalHeckeRing

-- In the localization away from `[K (p I) K]`, the inverse of `[K (p I) K]` is the double coset
-- `[K (p⁻¹ I) K]`.
example :
    letI := (padicIntegralToRationalRingHom n p ℤ).toAlgebra
    haveI := isLocalization_away_padicScalarElem n p ℤ
    IsLocalization.Away.invSelf (padicScalarElem n p ℤ) =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨(padicScalar n p)⁻¹, Submonoid.mem_top _⟩) 1 := by
  let _ := (padicIntegralToRationalRingHom n p ℤ).toAlgebra
  have := isLocalization_away_padicScalarElem n p ℤ
  rw [← val_inv_padicScalarUnit]
  refine Units.eq_inv_of_mul_eq_one_left ?_
  rw [val_padicScalarUnit]
  exact IsLocalization.Away.mul_invSelf (S := PadicRationalHeckeRing n p) (padicScalarElem n p ℤ)

end TauCeti.Examples.PadicLocalization
