/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Frobenius
import TauCeti.Algebra.Algebra.Epi
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.NumberTheory.NumberField.Unramified.LocalizationAway
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Localization.Action
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# The Galois action on a ring of integers away from an integer

Let `K` be a number field, `Δ` an integer and `R = (𝓞 K)[1/Δ]`. The automorphisms of `K` act on `R`.
Suppose that `Δ` is divisible by the discriminant of `K`. If an automorphism is a Frobenius at every
prime of `K` above a rational prime `p`, then its action on `R` lifts the `p`-th power map of
`R / p`. The reason is that `R / p` is reduced, as `R` is étale over `ℤ`, so the congruence can be
checked modulo the primes above `p`.

## Main definitions

* `NumberField.localizationAut Δ R`: the action of the automorphisms of `K` on a localization `R` of
  `𝓞 K` away from `Δ`.

## Main results

* `NumberField.localizationAut_algebraMap_of_isEpi`: the action fixes the image of a ring that is
  epi over `ℤ`.
* `NumberField.localizationAut_sub_pow_mem_span`: an automorphism that is a Frobenius at all primes
  above `p` lifts the `p`-th power map of `R / p`.
-/

public section

open Ideal TauCeti

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (Δ : ℤ) (R : Type*) [CommRing R] [Algebra (𝓞 K) R]
  [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R]

/-- The action of the automorphisms of `K` on a localization `R` of `𝓞 K` away from an integer
`Δ`. -/
noncomputable def localizationAut : (K ≃ₐ[ℚ] K) →* (R ≃+* R) :=
  IsLocalization.localizationRingAut (S := Algebra.algebraMapSubmonoid (𝓞 K) (.powers Δ)) R
    (IsLocalization.isUnit_algebraMap_smul R)

@[simp]
theorem localizationAut_algebraMap (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    localizationAut Δ R σ (algebraMap _ R x) = algebraMap _ R (σ • x) :=
  IsLocalization.localizationRingAut_algebraMap ..

@[simp]
theorem localizationAut_symm_algebraMap (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    (localizationAut Δ R σ).symm (algebraMap _ R x) = algebraMap _ R (σ⁻¹ • x) := by
  simp [RingEquiv.symm_apply_eq]

/-- The automorphisms of `K` fix the image in `R` of a ring that is epi over `ℤ`, for instance of
`ℤ[1/Δ]`. -/
@[simp]
theorem localizationAut_algebraMap_of_isEpi {A : Type*} [CommRing A] [Algebra A R]
    [Algebra.IsEpi ℤ A] (σ : K ≃ₐ[ℚ] K) (a : A) :
    localizationAut Δ R σ (algebraMap A R a) = algebraMap A R a :=
  Algebra.IsEpi.ringHom_apply_algebraMap_eq (localizationAut Δ R σ : R →+* R) (RingHom.id R) a

@[simp]
theorem localizationAut_symm_algebraMap_of_isEpi {A : Type*} [CommRing A] [Algebra A R]
    [Algebra.IsEpi ℤ A] (σ : K ≃ₐ[ℚ] K) (a : A) :
    (localizationAut Δ R σ).symm (algebraMap A R a) = algebraMap A R a := by
  simp [RingEquiv.symm_apply_eq]

variable {Δ} in
/-- **Global Frobenius lifts.** Let `discr K ∣ Δ`. If `σ` is a Frobenius at every prime of `K` above
the rational prime `p`, then its extension to `R = (𝓞 K)[1/Δ]` lifts the `p`-th power map modulo
`p`. -/
theorem localizationAut_sub_pow_mem_span (hΔ : discr K ∣ Δ) {p : ℕ} (hp : p.Prime)
    {σ : K ≃ₐ[ℚ] K}
    (hσ : ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})], IsArithFrobAt ℤ σ Q)
    (a : R) : localizationAut Δ R σ a - a ^ p ∈ span {(p : R)} := by
  have := Fact.mk hp
  have := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  have hred : IsReduced (R ⧸ span {(p : R)}) := by
    have := TauCeti.isReduced_quotient_map_of_smooth ℤ R (span {(p : ℤ)})
    rwa [map_span, Set.image_singleton, map_natCast] at this
  have hp0 : (p : R ⧸ span {(p : R)}) = 0 := by
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self (p : R))
  -- Both sides define ring homomorphisms `R → R / p`, so it suffices to compare them on `𝓞 K`.
  suffices (Ideal.Quotient.mk (span {(p : R)})).comp (localizationAut Δ R σ).toRingHom =
      (powRingHom _ p hp0).comp (Ideal.Quotient.mk (span {(p : R)})) by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_pow]
    simpa using RingHom.congr_fun this a
  refine IsLocalization.ringHom_ext (.powers (algebraMap ℤ (𝓞 K) Δ)) (RingHom.ext fun x ↦ ?_)
  suffices algebraMap (𝓞 K) R (σ • x - x ^ p) ∈ span {(p : R)} by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero, map_pow, map_pow] at this
    simpa using this
  -- As `R / p` is reduced, it suffices to work modulo the primes of `R` that contain `p`.
  rw [← ((isRadical_iff_quotient_reduced _).mpr hred).radical, radical_eq_sInf, mem_sInf]
  rintro P ⟨hP, _⟩
  have : (P.under (𝓞 K)).LiesOver (span {(p : ℤ)}) :=
    (liesOver_span_iff IsPrime.ne_top' (Nat.prime_iff_prime_int.mp hp)).mpr
      (by simpa [mem_under] using hP (mem_span_singleton_self _))
  have hx := hσ (P.under (𝓞 K)) x
  rw [natCard_quotient_under_of_liesOver (n := p)] at hx
  simpa [mem_under] using hx

end NumberField
