/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Commutativity

import TauCeti.NumberTheory.HeckeRing.Map.Submonoid.Localization
import TauCeti.NumberTheory.Padics.Matrix

/-!
# The rational local Hecke ring of `GL_n` as a central localization

Let `K = GL_n(ℤ_p)` and let `S` be a commutative coefficient semiring. The rational local Hecke
ring `H(K, GL_n(ℚ_p))` over `S` is the localization of the integral one
`H(K, M_n(ℤ_p) ∩ GL_n(ℚ_p))` away from the central coset `[K (p I) K]`
(`HeckeRing.GLn.padicScalarElem`), along the inclusion
`HeckeRing.GLn.padicIntegralToRationalRingHom`. The coset becomes the unit
`HeckeRing.GLn.padicScalarUnit`, and a basis element `[K g K]` times `[K (p I) K]^k` is
`[K (p^k g) K]`, which is integral once `p^k g` has entries in `ℤ_p`. The inclusion is injective,
so it has zero kernel and equal images have equal preimages: the equality criterion of the
localization holds with exponent `0`. An integral element becomes a unit in the rational ring
exactly when it divides a power of `[K (p I) K]` in the integral one. The inverse of `[K (p I) K]`
in the localization is the double coset `[K (p⁻¹ I) K]`.

By the universal property a ring homomorphism out of the integral ring extends to the rational one
exactly when it sends `[K (p I) K]` to a unit. The extension is
`HeckeCosetModule.mapSubmonoidLift`, for any coefficient semiring and any target semiring. The
clearing of denominators is likewise a case of
`HeckeCosetModule.exists_single_pow_mul_mem_range_mapSubmonoidRingHom`.

The localization is taken for the commutative structures `commSemiringPadicIntegralHeckeRing` and
`commSemiringPadicRationalHeckeRing` of `HeckeRing/GLn/Padic/Commutativity.lean`, activated as
local instances.

## Main results

* `HeckeRing.GLn.exists_mul_padicScalarUnit_pow_eq`: every element of the rational ring times a
  power of `[K (p I) K]` is integral.
* `HeckeRing.GLn.isLocalization_away_padicScalarElem`: the rational local Hecke ring is the
  localization of the integral one away from `[K (p I) K]`.
* `HeckeRing.GLn.invSelf_padicScalarElem`: there the inverse of `[K (p I) K]` is `[K (p⁻¹ I) K]`.

## References

* [J. A. Rhodes and T. R. Shemanske,
  *Rationality theorems for Hecke operators on GL_n*][rhodes1999], §3.2.
-/

public section

open Matrix Subgroup TauCeti
open scoped HeckeCosetModule

namespace HeckeRing.GLn

variable (n p : ℕ) [Fact p.Prime]

section CentralCoset

variable (S : Type*) [Semiring S]

/-- **Denominator clearing in the rational local Hecke ring**: every element times a power of the
central unit `[K (p I) K]` lies in the integral local Hecke ring. -/
theorem exists_mul_padicScalarUnit_pow_eq
    (z : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) :
    ∃ (k : ℕ) (a : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S),
      z * (padicScalarUnit n p S :
          𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) ^ k =
        padicIntegralToRationalRingHom n p S a := by
  have hp := padicScalar_mem_center n p
  obtain ⟨k, a, ha⟩ := HeckeCosetModule.exists_single_pow_mul_mem_range_mapSubmonoidRingHom S le_top
    (z := ⟨padicScalar n p, padicScalar_mem_padicIntEntries n p⟩) (center_le_normalizer _ hp)
    (fun g _ ↦ by
      obtain ⟨k, A, hA⟩ :=
        exists_map_padicInt_eq_pow_smul (p := p) (g : Matrix (Fin n) (Fin n) ℚ_[p])
      refine ⟨k, mem_padicIntEntries_iff.2 ⟨A, ?_⟩⟩
      rw [hA, ← mem_center_iff.1 (pow_mem hp k) g, coe_mul_padicScalar_pow]) z
  rw [← padicScalarElem_def, ← padicIntegralToRationalRingHom_def, ← val_padicScalarUnit] at ha
  -- `[K (p I) K]` is central in the rational ring, so its power can be moved to the right.
  have hu : (padicScalarUnit n p S).val ∈ Submonoid.center
      (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) := by
    rw [val_padicScalarUnit_eq_single]
    exact HeckeCosetModule.single_mem_center S
      (Submonoid.mem_center_iff.2 fun g ↦ Subtype.ext (mem_center_iff.1 hp g))
  exact ⟨k, a, (Submonoid.mem_center_iff.1 (pow_mem hu k) z).trans ha.symm⟩

end CentralCoset

section Localization

variable (S : Type*) [CommSemiring S]

attribute [local instance] commSemiringPadicIntegralHeckeRing commSemiringPadicRationalHeckeRing

/-- **The rational local Hecke ring is the localization of the integral one away from the central
coset `[K (p I) K]`**, along the inclusion `padicIntegralToRationalRingHom`, over every commutative
coefficient semiring `S`, for the commutative structures `commSemiringPadicIntegralHeckeRing` and
`commSemiringPadicRationalHeckeRing`. -/
theorem isLocalization_away_padicScalarElem :
    letI := (padicIntegralToRationalRingHom n p S).toAlgebra
    IsLocalization.Away (padicScalarElem n p S)
      (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) :=
  letI := (padicIntegralToRationalRingHom n p S).toAlgebra
  IsLocalization.Away.mk _ (isUnit_padicIntegralToRationalRingHom_padicScalarElem n p S)
    (fun z ↦ by
      obtain ⟨k, a, h⟩ := exists_mul_padicScalarUnit_pow_eq n p S z
      exact ⟨k, a, by rwa [RingHom.algebraMap_toAlgebra, ← val_padicScalarUnit]⟩)
    (fun _ _ h ↦ ⟨0, by rw [padicIntegralToRationalRingHom_injective n p S h]⟩)

/-- In the localization away from `[K (p I) K]`, the inverse `IsLocalization.Away.invSelf` of
`[K (p I) K]` is the double coset `[K (p⁻¹ I) K]`. -/
theorem invSelf_padicScalarElem :
    letI := (padicIntegralToRationalRingHom n p S).toAlgebra
    haveI := isLocalization_away_padicScalarElem n p S
    IsLocalization.Away.invSelf (padicScalarElem n p S) =
      HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨(padicScalar n p)⁻¹, Submonoid.mem_top _⟩) 1 := by
  let _ := (padicIntegralToRationalRingHom n p S).toAlgebra
  have := isLocalization_away_padicScalarElem n p S
  rw [← val_inv_padicScalarUnit]
  refine Units.eq_inv_of_mul_eq_one_left ?_
  rw [val_padicScalarUnit]
  exact IsLocalization.Away.mul_invSelf (padicScalarElem n p S)

end Localization

end HeckeRing.GLn
