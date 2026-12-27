/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap.PNat
public import TauCeti.RingTheory.LambdaRing.Arithmetic.Perfection
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Algebra.Epi
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.NumberTheory.NumberField.Unramified.LocalizationAway
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.LambdaRing.Arithmetic.FrobeniusLift
import TauCeti.RingTheory.Localization.Action
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# The `Λ`-structure on the ring of integers of an abelian number field away from its discriminant

Let `K` be a number field, `Δ` an integer divisible by the discriminant of `K`, and
`R = (𝓞 K)[1/Δ]`. The automorphisms of `K` act on `R`. If an automorphism is a Frobenius at every
prime of `K` above a rational prime `p`, then its action on `R` lifts the `p`-th power map of
`R / p`. The reason is that `R / p` is reduced, as `R` is étale over `ℤ`, so the congruence can be
checked modulo the primes above `p`.

If `K` is abelian over `ℚ`, there is such an automorphism for each `p ∤ Δ`, the Artin automorphism
at `p`, and these automorphisms commute (`NumberField.artinAut`). At a prime `p ∣ Δ` the ring
`R / p` is zero and we take the identity. By Wilkerson's theorem these Frobenius lifts are the Adams
operations of a `Λ`-structure on `R`. It is perfect, since the Adams operations are automorphisms.

## Main definitions

* `NumberField.localizationAut Δ R`: the action of the automorphisms of `K` on a localization `R` of
  `𝓞 K` away from `Δ`.
* `NumberField.abelianLambdaStructure R hΔ`: the `Λ`-structure on `R` with Adams operations
  `artinAut hΔ m`.

## Main results

* `NumberField.localizationAut_sub_pow_mem_span`: an automorphism that is a Frobenius at all primes
  above `p` lifts the `p`-th power map of `R / p`.
* `NumberField.isPerfect_abelianLambdaStructure`: the `Λ`-structure is perfect.

## References

* C. Wilkerson, *Lambda rings, binomial domains, and vector bundles over CP(∞)*, Comm. Algebra 10
  (1982), 311–328.
-/

public section

open Ideal TauCeti

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section Aut

variable (Δ : ℤ) (R : Type*) [CommRing R] [Algebra (𝓞 K) R]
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

/-- The automorphisms of `K` fix the image in `R` of a ring that is epi over `ℤ`, for instance of
`ℤ[1/Δ]`. -/
@[simp]
theorem localizationAut_algebraMap_of_isEpi {A : Type*} [CommRing A] [Algebra A R]
    [Algebra.IsEpi ℤ A] (σ : K ≃ₐ[ℚ] K) (a : A) :
    localizationAut Δ R σ (algebraMap A R a) = algebraMap A R a :=
  Algebra.IsEpi.ringHom_apply_algebraMap_eq (localizationAut Δ R σ : R →+* R) (RingHom.id R) a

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

end Aut

section Abelian

variable [IsAbelianGalois ℚ K] {Δ : ℤ}

variable (R : Type*) [CommRing R] [Algebra (𝓞 K) R]
  [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R]

/-- **The `Λ`-structure of an abelian number field.** For `K / ℚ` abelian and `discr K ∣ Δ`, the
`Λ`-structure on `R = (𝓞 K)[1/Δ]` whose Adams operation `ψ_m` is the action of `artinAut hΔ m`. -/
noncomputable def abelianLambdaStructure (hΔ : discr K ∣ Δ) : ArithmeticLambdaStructure R :=
  haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  haveI := Module.isTorsionFree_int_iff_hasUniqueDiv.mp (inferInstance : Module.IsTorsionFree ℤ R)
  .ofAdams
    { toFun m := (localizationAut Δ R (artinAut hΔ m)).toRingHom
      map_one' := by ext; simp
      map_mul' m n := by ext; simp } fun p hp a ↦ by
    by_cases h : ((p : ℕ) : ℤ) ∣ Δ
    · have hu : IsUnit ((p : ℕ) : R) := by
        simpa using isUnit_of_dvd_unit
          (map_dvd ((algebraMap (𝓞 K) R).comp (algebraMap ℤ (𝓞 K))) h)
          (IsLocalization.Away.algebraMap_isUnit (S := R) (algebraMap ℤ (𝓞 K) Δ))
      rw [span_singleton_eq_top.mpr hu]
      exact Submodule.mem_top
    · exact localizationAut_sub_pow_mem_span R hΔ hp
        (fun Q _ _ ↦ isArithFrobAt_artinAut hΔ (p := ⟨p, hp⟩) h Q) a

@[simp]
theorem adams_abelianLambdaStructure (hΔ : discr K ∣ Δ) (m : ℕ+) (a : R) :
    (abelianLambdaStructure R hΔ).adams m a = localizationAut Δ R (artinAut hΔ m) a := by
  simp [abelianLambdaStructure]

/-- The Adams operations of `abelianLambdaStructure` are bijective. -/
theorem isPerfect_abelianLambdaStructure (hΔ : discr K ∣ Δ) :
    (abelianLambdaStructure R hΔ).IsPerfect :=
  ArithmeticLambdaStructure.isPerfect_iff.mpr fun m ↦ by
    convert (localizationAut Δ R (artinAut hΔ m)).bijective
    exact funext fun a ↦ adams_abelianLambdaStructure R hΔ m a

/-- The inverse of the Adams operation `ψ_m` is the action of the inverse of `artinAut hΔ m`. -/
@[simp]
theorem adamsEquiv_symm_abelianLambdaStructure (hΔ : discr K ∣ Δ) (m : ℕ+) (a : R) :
    ((isPerfect_abelianLambdaStructure R hΔ).adamsEquiv m).symm a =
      localizationAut Δ R (artinAut hΔ m)⁻¹ a := by
  rw [RingEquiv.symm_apply_eq]
  simp

end Abelian

end NumberField
