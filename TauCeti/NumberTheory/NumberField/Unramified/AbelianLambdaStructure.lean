/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
public import TauCeti.RingTheory.LambdaRing.Arithmetic.Perfection
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Algebra.Epi
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.Data.PNat.PrimesLift
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Unramified.LocalizationAway
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.LambdaRing.Arithmetic.FrobeniusLift
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# The `Λ`-structure on the ring of integers of an abelian number field away from its discriminant

Let `K` be a number field, `Δ` an integer divisible by the discriminant of `K`, and
`R = (𝓞 K)[1/Δ]`. The automorphisms of `K` act on `R`. If an automorphism is a Frobenius at every
prime of `K` above a rational prime `p`, then its action on `R` lifts the `p`-th power map of
`R / p`. The reason is that `R / p` is reduced, as `R` is étale over `ℤ`, so the congruence can be
checked modulo the primes above `p`.

If `K` is abelian over `ℚ`, there is such an automorphism for each `p ∤ Δ`, the Artin automorphism
at `p`, and these automorphisms commute. At a prime `p ∣ Δ` the ring `R / p` is zero and we take the
identity. By Wilkerson's theorem these Frobenius lifts are the Adams operations of a `Λ`-structure
on `R`. It is perfect, since the Adams operations are automorphisms.

## Main definitions

* `NumberField.localizationAut Δ R`: the action of the automorphisms of `K` on a localization `R` of
  `𝓞 K` away from `Δ`.
* `NumberField.artinAut hΔ`: for `K` abelian over `ℚ`, the monoid homomorphism `ℕ+ →* Gal(K/ℚ)`
  given by the Artin automorphisms at the primes `p ∤ Δ` and the identity at the primes `p ∣ Δ`.
* `NumberField.abelianLambdaStructure R hΔ`: the `Λ`-structure on `R` with Adams operations
  `artinAut hΔ m`.

## Main results

* `NumberField.localizationAut_sub_pow_mem_span`: an automorphism that is a Frobenius at all primes
  above `p` lifts the `p`-th power map of `R / p`.
* `NumberField.isArithFrobAt_artinAut`, `NumberField.artinAut_eq_of_isArithFrobAt`: the
  characterization of `artinAut hΔ p` for `p ∤ Δ`.
* `NumberField.isPerfect_abelianLambdaStructure`: the `Λ`-structure is perfect.

## References

* C. Wilkerson, *Lambda rings, binomial domains, and vector bundles over CP(∞)*, Comm. Algebra 10
  (1982), 311–328.
-/

public section

open Ideal IsDedekindDomain TauCeti

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section Aut

variable (Δ : ℤ) (R : Type*) [CommRing R] [Algebra (𝓞 K) R]
  [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R]

/-- The automorphism of `R` that extends the action of `σ` on `𝓞 K`. -/
private noncomputable def localizationEquiv (σ : K ≃ₐ[ℚ] K) : R ≃+* R :=
  IsLocalization.ringEquivOfRingEquiv (M := .powers (algebraMap ℤ (𝓞 K) Δ))
    (T := .powers (algebraMap ℤ (𝓞 K) Δ)) R R (RingOfIntegers.mapRingEquiv (σ : K ≃+* K))
    (by rw [Submonoid.map_powers]; congr 1; simp)

private theorem localizationEquiv_algebraMap (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    localizationEquiv Δ R σ (algebraMap _ R x) = algebraMap _ R (σ • x) :=
  IsLocalization.ringEquivOfRingEquiv_eq ..

/-- The action of the automorphisms of `K` on a localization `R` of `𝓞 K` away from an integer
`Δ`. -/
noncomputable def localizationAut : (K ≃ₐ[ℚ] K) →* (R ≃+* R) where
  toFun := localizationEquiv Δ R
  map_one' := RingEquiv.toRingHom_injective <|
    IsLocalization.ringHom_ext (.powers (algebraMap ℤ (𝓞 K) Δ)) <| RingHom.ext fun x ↦ by
      simpa using localizationEquiv_algebraMap Δ R 1 x
  map_mul' σ τ := RingEquiv.toRingHom_injective <|
    IsLocalization.ringHom_ext (.powers (algebraMap ℤ (𝓞 K) Δ)) <| RingHom.ext fun x ↦ by
      simp [localizationEquiv_algebraMap, mul_smul]

@[simp]
theorem localizationAut_algebraMap (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    localizationAut Δ R σ (algebraMap _ R x) = algebraMap _ R (σ • x) :=
  localizationEquiv_algebraMap Δ R σ x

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
  have hmax : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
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
  have hpP : (p : ℤ) ∈ (P.under (𝓞 K)).under ℤ := by
    simpa [mem_under] using hP (mem_span_singleton_self _)
  have : (P.under (𝓞 K)).LiesOver (span {(p : ℤ)}) :=
    ⟨hmax.eq_of_le IsPrime.ne_top' (by simpa [span_le] using hpP)⟩
  have hx := hσ (P.under (𝓞 K)) x
  rwa [natCard_quotient_under_of_liesOver (n := p)] at hx

end Aut

section Abelian

variable [IsAbelianGalois ℚ K] {Δ : ℤ}

open NumberFieldArithmetic

omit [IsAbelianGalois ℚ K] in
private theorem isUnramifiedAt_int (hΔ : discr K ∣ Δ) {p : Nat.Primes}
    (hp : ¬ ((p : ℕ) : ℤ) ∣ Δ) (Q : Ideal (𝓞 K)) [Q.IsPrime] (hpQ : ((p : ℕ) : 𝓞 K) ∈ Q) :
    Algebra.IsUnramifiedAt ℤ Q :=
  (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.mp p.property)).mp
    (fun h ↦ hp (h.trans hΔ)) Q ‹_› (by simpa using hpQ)

omit [IsAbelianGalois ℚ K] in
private theorem isUnramifiedAt_primesEquiv_symm (hΔ : discr K ∣ Δ) {p : Nat.Primes}
    (hp : ¬ ((p : ℕ) : ℤ) ∣ Δ) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
  rw [isUnramifiedAt_ringOfIntegers_rat_iff]
  have : ((p : ℕ) : 𝓞 ℚ) ∈ Q.under (𝓞 ℚ) := by
    rw [← Q.over_def ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal,
      Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm]
    exact mem_span_singleton_self _
  exact isUnramifiedAt_int hΔ hp Q (by simpa [mem_under] using this)

open scoped Classical in
/-- **Artin automorphisms.** Let `K / ℚ` be abelian and `discr K ∣ Δ`. This is the monoid
homomorphism `ℕ+ →* Gal(K/ℚ)` that sends a prime `p ∤ Δ` to the Artin automorphism of `K` at `p`
and a prime `p ∣ Δ` to the identity. So the image of `m` is `∏ p ∤ Δ, Frob_p ^ v_p(m)`. -/
noncomputable def artinAut (hΔ : discr K ∣ Δ) : ℕ+ →* (K ≃ₐ[ℚ] K) :=
  pnatPrimesLift (fun p ↦ if hp : ((p : ℕ) : ℤ) ∣ Δ then 1 else
    artinElement (fun _ _ ↦ mul_comm' _ _)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal
      fun Q _ _ ↦ isUnramifiedAt_primesEquiv_symm hΔ hp Q) fun _ _ ↦ mul_comm' _ _

/-- For a prime `p ∣ Δ` the automorphism `artinAut hΔ p` is the identity. -/
theorem artinAut_eq_one_of_dvd (hΔ : discr K ∣ Δ) {p : Nat.Primes}
    (h : ((p : ℕ) : ℤ) ∣ Δ) : artinAut (K := K) hΔ p = 1 :=
  (pnatPrimesLift_apply_prime _ _ p).trans (dite_eq_left h)

/-- For a prime `p ∤ Δ` the automorphism `artinAut hΔ p` is a Frobenius at every prime above `p`. -/
theorem isArithFrobAt_artinAut (hΔ : discr K ∣ Δ) {p : Nat.Primes}
    (h : ¬ ((p : ℕ) : ℤ) ∣ Δ)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {((p : ℕ) : ℤ)})] :
    IsArithFrobAt ℤ (artinAut hΔ (p : ℕ+)) Q := by
  have : Q.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal := by
    rw [Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm]
    refine ⟨?_⟩
    rw [under_ringOfIntegers_rat_eq_map, ← Q.over_def (span {((p : ℕ) : ℤ)}), map_span]
    simp
  rw [← isArithFrobAt_ringOfIntegers_rat_iff]
  have e : artinAut (K := K) hΔ p = _ :=
    (pnatPrimesLift_apply_prime _ _ p).trans (dite_eq_right h)
  rw [e]
  exact isArithFrobAt_artinElement _ _ _ Q

/-- For a prime `p ∤ Δ` the automorphism `artinAut hΔ p` is the only Frobenius at a prime above
`p`. -/
theorem artinAut_eq_of_isArithFrobAt (hΔ : discr K ∣ Δ) {p : Nat.Primes}
    (h : ¬ ((p : ℕ) : ℤ) ∣ Δ)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {((p : ℕ) : ℤ)})] {σ : K ≃ₐ[ℚ] K}
    (hσ : IsArithFrobAt ℤ σ Q) : artinAut hΔ (p : ℕ+) = σ := by
  have hu : Algebra.IsUnramifiedAt ℤ Q :=
    isUnramifiedAt_int hΔ h Q ((natCast_mem_iff_dvd_of_liesOver Q).mpr dvd_rfl)
  rw [← isUnramifiedAt_ringOfIntegers_rat_iff] at hu
  exact isArithFrobAt_eq_of_isUnramifiedAt
    ((isArithFrobAt_ringOfIntegers_rat_iff _ Q).mpr (isArithFrobAt_artinAut hΔ h Q))
    ((isArithFrobAt_ringOfIntegers_rat_iff _ Q).mpr hσ)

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
