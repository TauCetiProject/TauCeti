/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Commutativity

import TauCeti.NumberTheory.Padics.Matrix
import TauCeti.RingTheory.Localization.Away.Basic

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
exactly when it divides a power of `[K (p I) K]` in the integral one, and by the universal property
a ring homomorphism out of the integral ring extends to the rational one exactly when it sends
`[K (p I) K]` to a unit. The inverse of `[K (p I) K]` in the localization is the double coset
`[K (p⁻¹ I) K]`.

The localization is taken for the commutative structures `commSemiringPadicIntegralHeckeRing` and
`commSemiringPadicRationalHeckeRing` of `HeckeRing/GLn/Padic/Commutativity.lean`, activated as
local instances.

## Main definitions

* `HeckeRing.GLn.padicRationalHeckeRingLift`: the extension to the rational local Hecke ring of a
  ring homomorphism out of the integral one that inverts `[K (p I) K]`. It follows the global
  `HeckeRing.GLn.pLocalRationalSubringLift` and its extension and uniqueness API.

## Main results

* `HeckeRing.GLn.exists_mul_padicScalarUnit_pow_eq`: every element of the rational ring times a
  power of `[K (p I) K]` is integral.
* `HeckeRing.GLn.isLocalization_away_padicScalarElem`: the rational local Hecke ring is the
  localization of the integral one away from `[K (p I) K]`.
* `HeckeRing.GLn.invSelf_padicScalarElem`: there the inverse of `[K (p I) K]` is `[K (p⁻¹ I) K]`.
* `HeckeRing.GLn.padicRationalHeckeRingLift_padicIntegralToRationalRingHom`,
  `HeckeRing.GLn.padicRationalHeckeRingLift_comp_padicIntegralToRationalRingHom`,
  `HeckeRing.GLn.padicRationalHeckeRingLift_single_inv_padicScalar`,
  `HeckeRing.GLn.padicRationalHeckeRing_ringHom_ext`,
  `HeckeRing.GLn.eq_padicRationalHeckeRingLift_iff`: the universal property, with the integral
  ring as source and the rational ring as target, into any semiring.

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

/-- A basis element `[K g K]` of the rational local Hecke ring times `[K (p I) K]^k` is the
integral basis element `[K (p^k g) K]`, once `g (p^k I)` has entries in `ℤ_p`. -/
private theorem single_mul_padicScalarUnit_pow (g : GL (Fin n) ℚ_[p]) (k : ℕ)
    (hg : g * padicScalar n p ^ k ∈ padicIntEntries (Fin n) p) (b : S) :
    HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨g, Submonoid.mem_top _⟩) b * (padicScalarUnit n p S :
          𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) ^ k =
      padicIntegralToRationalRingHom n p S (HeckeCosetModule.single S
        (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p) ⟨_, hg⟩) b) := by
  rw [← Units.val_pow_eq_pow_val, val_padicScalarUnit_pow]
  simp only [padicIntegralToRationalRingHom_single, HeckeCoset.map_mk]
  rw [← HeckeCosetModule.smul_single_one (b := b), ← HeckeCosetModule.smul_single_one (b := b)]
  -- Pull `b` out of the left factor; the coefficient-`1` product is the normalizer product
  -- `[K g K] [K (p^k I) K] = [K (g p^k) K]` for the central `(p I)^k`.
  rw [HeckeCosetModule.mul_def, HeckeCosetModule.smul_mul, ← HeckeCosetModule.mul_def,
    HeckeCosetModule.single_mul_single_of_mem_normalizer_right S
      (center_le_normalizer _ (pow_mem (padicScalar_mem_center n p) k))]
  -- Both sides are the double coset of the matrix `g (p I)^k`.
  exact congrArg (b • HeckeCosetModule.single S · 1) (HeckeCoset.mk_congr_val (by simp))

/-- **Denominator clearing in the rational local Hecke ring**: every element times a power of the
central unit `[K (p I) K]` lies in the integral local Hecke ring. -/
theorem exists_mul_padicScalarUnit_pow_eq
    (z : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) :
    ∃ (k : ℕ) (a : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S),
      z * (padicScalarUnit n p S :
          𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) ^ k =
        padicIntegralToRationalRingHom n p S a := by
  induction z using HeckeCosetModule.induction_linear with
  | h0 => exact ⟨0, 0, by rw [zero_mul, map_zero]⟩
  | hadd z₁ z₂ h₁ h₂ =>
    obtain ⟨k₁, a₁, h₁⟩ := h₁
    obtain ⟨k₂, a₂, h₂⟩ := h₂
    refine ⟨k₁ + k₂, a₁ * padicScalarElem n p S ^ k₂ + a₂ * padicScalarElem n p S ^ k₁, ?_⟩
    -- Map the numerator and use the induction hypotheses; then only powers of the unit move.
    simp only [map_add, map_mul, map_pow, ← val_padicScalarUnit, ← h₁, ← h₂]
    simp only [add_mul, mul_assoc, ← pow_add, add_comm k₂ k₁]
  | hsingle D b =>
    induction D using HeckeCoset.induction with
    | h g =>
      obtain ⟨g, -⟩ := g
      obtain ⟨k, A, hA⟩ :=
        exists_map_padicInt_eq_pow_smul (p := p) (g : Matrix (Fin n) (Fin n) ℚ_[p])
      exact ⟨k, _, single_mul_padicScalarUnit_pow n p S g k
        (mem_padicIntEntries_iff.mpr ⟨A, hA.trans (coe_mul_padicScalar_pow n p g k).symm⟩) b⟩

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

variable {n p S} {R : Type*} [Semiring R]

/-- **The universal property of the central localization**: a ring homomorphism `g` from the
integral local Hecke ring to a semiring `R` that sends `[K (p I) K]` to a unit extends along the
inclusion `padicIntegralToRationalRingHom` to the rational local Hecke ring, uniquely by
`padicRationalHeckeRing_ringHom_ext`. This is the local counterpart of the global
`HeckeRing.GLn.pLocalRationalSubringLift`, whose extension and uniqueness API it follows. -/
noncomputable def padicRationalHeckeRingLift
    (g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S →+* R)
    (hg : IsUnit (g (padicScalarElem n p S))) :
    𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S →+* R :=
  letI := (padicIntegralToRationalRingHom n p S).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p S
  IsLocalization.Away.liftNoncomm (padicScalarElem n p S) g hg

/-- `padicRationalHeckeRingLift` extends `g` along `padicIntegralToRationalRingHom`. -/
@[simp]
theorem padicRationalHeckeRingLift_padicIntegralToRationalRingHom
    (g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S →+* R)
    (hg : IsUnit (g (padicScalarElem n p S)))
    (a : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S) :
    padicRationalHeckeRingLift g hg (padicIntegralToRationalRingHom n p S a) = g a :=
  letI := (padicIntegralToRationalRingHom n p S).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p S
  IsLocalization.Away.liftNoncomm_eq (padicScalarElem n p S) g hg a

/-- Precomposing `padicRationalHeckeRingLift g hg` with `padicIntegralToRationalRingHom` gives
`g`. -/
@[simp]
theorem padicRationalHeckeRingLift_comp_padicIntegralToRationalRingHom
    (g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S →+* R)
    (hg : IsUnit (g (padicScalarElem n p S))) :
    (padicRationalHeckeRingLift g hg).comp (padicIntegralToRationalRingHom n p S) = g :=
  letI := (padicIntegralToRationalRingHom n p S).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p S
  IsLocalization.Away.liftNoncomm_comp (padicScalarElem n p S) g hg

/-- `padicRationalHeckeRingLift g hg` sends `[K (p⁻¹ I) K]`, the inverse of the central unit
`padicScalarUnit`, to the inverse of `g [K (p I) K]`. The left-hand side is stated with the basis
element, the simp normal form of `↑(padicScalarUnit n p S)⁻¹` (`val_inv_padicScalarUnit`), which
is `IsLocalization.Away.invSelf` (`invSelf_padicScalarElem`). -/
@[simp]
theorem padicRationalHeckeRingLift_single_inv_padicScalar
    (g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S →+* R)
    (hg : IsUnit (g (padicScalarElem n p S))) :
    padicRationalHeckeRingLift g hg (HeckeCosetModule.single S (HeckeCoset.mk
        (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p) ⟨(padicScalar n p)⁻¹, Submonoid.mem_top _⟩)
        1) = ↑hg.unit⁻¹ := by
  let _ := (padicIntegralToRationalRingHom n p S).toAlgebra
  have := isLocalization_away_padicScalarElem n p S
  -- The lift of `1 / [K (p I) K]`, at numerator `1`.
  have h := IsLocalization.Away.liftNoncomm_divBy
    (S := 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S)
    (padicScalarElem n p S) g hg 1
  rw [TauCeti.Localization.divBy_one, invSelf_padicScalarElem, map_one, one_mul] at h
  exact h

/-- Ring homomorphisms out of the rational local Hecke ring are determined by their restrictions
to the integral one. -/
theorem padicRationalHeckeRing_ringHom_ext
    {f₁ f₂ : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S →+* R}
    (h : f₁.comp (padicIntegralToRationalRingHom n p S) =
      f₂.comp (padicIntegralToRationalRingHom n p S)) : f₁ = f₂ :=
  letI := (padicIntegralToRationalRingHom n p S).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p S
  IsLocalization.ringHom_ext (Submonoid.powers (padicScalarElem n p S)) h

/-- A ring homomorphism out of the rational local Hecke ring is `padicRationalHeckeRingLift g hg`
exactly when its restriction to the integral one is `g`. -/
theorem eq_padicRationalHeckeRingLift_iff
    (g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S →+* R)
    (hg : IsUnit (g (padicScalarElem n p S)))
    (f : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S →+* R) :
    f = padicRationalHeckeRingLift g hg ↔ f.comp (padicIntegralToRationalRingHom n p S) = g :=
  letI := (padicIntegralToRationalRingHom n p S).toAlgebra
  haveI := isLocalization_away_padicScalarElem n p S
  ⟨fun h ↦ h ▸ padicRationalHeckeRingLift_comp_padicIntegralToRationalRingHom g hg,
    fun h ↦ (IsLocalization.Away.liftNoncomm_unique (padicScalarElem n p S) g hg (j := f)
      (fun a ↦ RingHom.congr_fun h a)).symm⟩

end Localization

end HeckeRing.GLn
