/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Mathlib.Algebra.Field.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Primes in arithmetic progressions of a number field

Let `K` be a number field, `𝔣` a nonzero ideal of `𝓞 K` and `a ∈ 𝓞 K` nonzero and prime to `𝔣`.
Dirichlet's theorem for `K` says that infinitely many principal primes `(c)` of `𝓞 K` have a
generator `c ≡ a (mod 𝔣)` with the same sign as `a` at every real place. More generally, for an
ideal `J` prime to `𝔣`, infinitely many primes `𝔭` are such that `J 𝔭 = (c)` for some such `c`.

Both follow from Chebotarev's theorem in the ray class field of the modulus with finite part `𝔣` and
every real place: each ray class contains infinitely many primes, and an ideal in the ray class of
`(a)` has a generator congruent to `a` with the signs of `a`.

The residue-degree form of Chebotarev's theorem moreover gives infinitely many primes of residue
degree one in each ray class.

## Main results

* `TauCeti.ClassFieldTheory.infinite_setOf_idealClass_eq`: every ray class contains infinitely
  many primes.
* `TauCeti.ClassFieldTheory.infinite_setOf_idealClass_eq_and_prime_absNorm`: every ray class
  contains infinitely many primes of prime absolute norm, that is, of residue degree one.
* `NumberField.infinite_setOf_span_eq_mul_asIdeal`: infinitely many primes `𝔭` satisfy
  `(c) = J 𝔭` with `c ≡ a (mod 𝔣)` of the same signs as `a`.
* `NumberField.infinite_setOf_span_eq_mul_asIdeal_and_prime_absNorm`: the same with primes `𝔭` of
  prime absolute norm.
* `NumberField.infinite_setOf_asIdeal_eq_span`: **Dirichlet's theorem on primes in arithmetic
  progressions** over a number field.

## Implementation notes

The class fields of Tau Ceti are constructed for fields in `Type`. The results of this file do not
mention them and hold in every universe. `NumberField.infinite_setOf_span_eq_mul_asIdeal`, together
with the condition that the primes have prime absolute norm, is transported along
`Shrink.ringEquiv K`, and the statements on ray classes are deduced from it.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §13.
* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SL_n`
  (n ≥ 3) and `Sp_2n` (n ≥ 2)*, Publ. Math. IHÉS 33 (1967), Appendix, (A.11).
-/

public section

open NumberField TauCeti.GlobalNumberFields
open Ideal (span)
open IsDedekindDomain (HeightOneSpectrum)

universe u

namespace TauCeti.ClassFieldTheory

/-- `infinite_setOf_idealClass_eq_and_prime_absNorm` for number fields in `Type`, by Chebotarev's
theorem in the ray class field restricted to primes of residue degree one. -/
private theorem infinite_setOf_idealClass_eq_and_prime_absNorm_zero {K : Type} [Field K]
    [NumberField K] (𝔪 : Modulus K) (g : RayClassGroup 𝔪) :
    {v : HeightOneSpectrum (𝓞 K) |
      (∃ hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪, idealClass 𝔪 ⟨v.asIdeal, hv⟩ = g) ∧
        (Ideal.absNorm v.asIdeal).Prime}.Infinite := by
  refine ((Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_inertiaDeg_eq_one K
    (rayClassField 𝔪) (ConjClasses.mk (rayClassArtinEquiv 𝔪 g))).sdiff
      𝔪.support.finite_toSet).mono ?_
  rintro v ⟨⟨hv, hdeg⟩, hv𝔪⟩
  have hv' : v.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
    NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
      (Ideal.isPrimeTo_asIdeal_iff.mpr hv𝔪)
  refine ⟨⟨hv', (rayClassArtinEquiv 𝔪).injective
    ((mem_frobeniusPrimeSet_rayClassField_iff hv').mp hv)⟩, ?_⟩
  -- The absolute norm is `p ^ f` with residue degree `f = 1`.
  rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, show v.asIdeal.inertiaDeg ℤ = 1 from hdeg,
    pow_one]
  exact TauCeti.prime_rationalPrimeBelow v

end TauCeti.ClassFieldTheory

namespace NumberField

/-- `infinite_setOf_span_eq_mul_asIdeal_and_prime_absNorm` for number fields in `Type`, where ray
class fields are available. -/
private theorem infinite_setOf_span_eq_mul_asIdeal_and_prime_absNorm_zero {K : Type} [Field K]
    [NumberField K] {𝔣 J : Ideal (𝓞 K)} {a : 𝓞 K} (h𝔣 : 𝔣 ≠ ⊥) (ha0 : a ≠ 0)
    (ha : IsCoprime (span {a}) 𝔣) (hJ0 : J ≠ ⊥) (hJ : IsCoprime J 𝔣) :
    {v : HeightOneSpectrum (𝓞 K) | (∃ c : 𝓞 K, c - a ∈ 𝔣 ∧
      IsTotallyPositive ((a * c : 𝓞 K) : K) ∧ span {c} = J * v.asIdeal) ∧
        (Ideal.absNorm v.asIdeal).Prime}.Infinite := by
  -- The modulus with finite part `𝔣` and every real place.
  let 𝔪 : Modulus K := ⟨𝔣, h𝔣, (Set.finite_univ (α := {w : InfinitePlace K // w.IsReal})).toFinset⟩
  have mem {I : Ideal (𝓞 K)} (hI0 : I ≠ ⊥) (hI : IsCoprime I 𝔣) : I ∈ integralIdealsPrimeTo 𝔪 :=
    Modulus.mem_integralIdealsPrimeTo.mpr
      (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨hI0, Ideal.isCoprime_iff_sup_eq.mp hI⟩)
  have ha' := mem (by simpa using ha0) ha
  refine (TauCeti.ClassFieldTheory.infinite_setOf_idealClass_eq_and_prime_absNorm_zero 𝔪
    ((idealClass 𝔪 ⟨J, mem hJ0 hJ⟩)⁻¹ * idealClass 𝔪 ⟨span {a}, ha'⟩)).mono ?_
  rintro v ⟨⟨hv, hclass⟩, hp⟩
  obtain ⟨c, hc, hca, hpos⟩ := exists_span_eq_of_idealClass_eq ha'
    (I := ⟨J, mem hJ0 hJ⟩ * ⟨v.asIdeal, hv⟩) (by rw [map_mul, hclass, mul_inv_cancel_left])
  rw [Submonoid.coe_mul] at hc
  refine ⟨⟨c, hca, isTotallyPositive_iff.mpr fun w hw ↦ ?_, hc⟩, hp⟩
  simpa using hpos ⟨w, hw⟩ (by simp [𝔪])

/-- The statement of `infinite_setOf_span_eq_mul_asIdeal_and_prime_absNorm` transports along an
isomorphism of fields. -/
private theorem infinite_setOf_span_eq_mul_asIdeal_and_prime_absNorm_of_ringEquiv {F K : Type*}
    [Field F] [NumberField F] [Field K] [NumberField K] (e : F ≃+* K)
    (h : ∀ {𝔣 J : Ideal (𝓞 F)} {a : 𝓞 F}, 𝔣 ≠ ⊥ → a ≠ 0 → IsCoprime (span {a}) 𝔣 → J ≠ ⊥ →
      IsCoprime J 𝔣 → {v : HeightOneSpectrum (𝓞 F) | (∃ c : 𝓞 F, c - a ∈ 𝔣 ∧
        IsTotallyPositive ((a * c : 𝓞 F) : F) ∧ span {c} = J * v.asIdeal) ∧
          (Ideal.absNorm v.asIdeal).Prime}.Infinite)
    {𝔣 J : Ideal (𝓞 K)} {a : 𝓞 K} (h𝔣 : 𝔣 ≠ ⊥) (ha0 : a ≠ 0) (ha : IsCoprime (span {a}) 𝔣)
    (hJ0 : J ≠ ⊥) (hJ : IsCoprime J 𝔣) :
    {v : HeightOneSpectrum (𝓞 K) | (∃ c : 𝓞 K, c - a ∈ 𝔣 ∧
      IsTotallyPositive ((a * c : 𝓞 K) : K) ∧ span {c} = J * v.asIdeal) ∧
        (Ideal.absNorm v.asIdeal).Prime}.Infinite := by
  let E : 𝓞 F ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv e
  -- Every ideal and every element of `𝓞 K` is transported from `𝓞 F`.
  have hsurj (I : Ideal (𝓞 K)) : ∃ I' : Ideal (𝓞 F), I'.map (E : 𝓞 F →+* 𝓞 K) = I :=
    ⟨_, Ideal.map_comap_of_surjective _ E.surjective I⟩
  have hcop {I I' : Ideal (𝓞 F)} (hI : IsCoprime (I.map (E : 𝓞 F →+* 𝓞 K))
      (I'.map (E : 𝓞 F →+* 𝓞 K))) : IsCoprime I I' := by
    simpa [Ideal.map_of_equiv] using hI.map (Ideal.mapHom (E.symm : 𝓞 K →+* 𝓞 F))
  obtain ⟨𝔣, rfl⟩ := hsurj 𝔣
  obtain ⟨J, rfl⟩ := hsurj J
  obtain ⟨a, rfl⟩ := E.surjective a
  refine ((h (by rintro rfl; exact h𝔣 Ideal.map_bot) (E.map_ne_zero_iff.mp ha0)
    (hcop (by simpa [Ideal.map_span] using ha)) (by rintro rfl; exact hJ0 Ideal.map_bot)
    (hcop hJ)).image (HeightOneSpectrum.equivOfRingEquiv E).injective.injOn).mono ?_
  rintro _ ⟨v, ⟨⟨c, hca, hpos, hc⟩, hp⟩, rfl⟩
  refine ⟨⟨E c, ?_, ?_, ?_⟩, ?_⟩
  · simpa using Ideal.mem_map_of_mem (E : 𝓞 F →+* 𝓞 K) hca
  · have hE : ((E a * E c : 𝓞 K) : K) = (e : F →+* K) ((a * c : 𝓞 F) : F) := by
      rw [← map_mul, RingHom.coe_coe]
      exact RingOfIntegers.mapRingEquiv_apply e _
    exact hE ▸ hpos.map (e : F →+* K)
  · rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv, ← Ideal.map_mul, ← hc, Ideal.map_span,
      Set.image_singleton, RingHom.coe_coe]
  · rwa [HeightOneSpectrum.asIdeal_equivOfRingEquiv, Ideal.absNorm_map_of_ringEquiv]

variable {K : Type u} [Field K] [NumberField K] {𝔣 J : Ideal (𝓞 K)} {a : 𝓞 K}

/-- **Primes of degree one completing a given ideal to a principal one in a progression.** Let `𝔣`
and `J` be coprime nonzero ideals of `𝓞 K` and `a ≠ 0` prime to `𝔣`. For infinitely many primes `𝔭`
of prime absolute norm, that is, of residue degree one, the ideal `J 𝔭` has a generator
`c ≡ a (mod 𝔣)` with the same sign as `a` at every real place. -/
theorem infinite_setOf_span_eq_mul_asIdeal_and_prime_absNorm (h𝔣 : 𝔣 ≠ ⊥) (ha0 : a ≠ 0)
    (ha : IsCoprime (span {a}) 𝔣) (hJ0 : J ≠ ⊥) (hJ : IsCoprime J 𝔣) :
    {v : HeightOneSpectrum (𝓞 K) | (∃ c : 𝓞 K, c - a ∈ 𝔣 ∧
      IsTotallyPositive ((a * c : 𝓞 K) : K) ∧ span {c} = J * v.asIdeal) ∧
        (Ideal.absNorm v.asIdeal).Prime}.Infinite := by
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : Shrink.{0} K ≃+* K := Shrink.ringEquiv K
  have : NumberField (Shrink.{0} K) := .of_ringEquiv K (Shrink.{0} K) e.symm
  exact infinite_setOf_span_eq_mul_asIdeal_and_prime_absNorm_of_ringEquiv e
    infinite_setOf_span_eq_mul_asIdeal_and_prime_absNorm_zero h𝔣 ha0 ha hJ0 hJ

/-- **Primes completing a given ideal to a principal one in a progression.** Let `𝔣` and `J` be
coprime nonzero ideals of `𝓞 K` and `a ≠ 0` prime to `𝔣`. For infinitely many primes `𝔭` the ideal
`J 𝔭` has a generator `c ≡ a (mod 𝔣)` with the same sign as `a` at every real place. -/
theorem infinite_setOf_span_eq_mul_asIdeal (h𝔣 : 𝔣 ≠ ⊥) (ha0 : a ≠ 0)
    (ha : IsCoprime (span {a}) 𝔣) (hJ0 : J ≠ ⊥) (hJ : IsCoprime J 𝔣) :
    {v : HeightOneSpectrum (𝓞 K) | ∃ c : 𝓞 K, c - a ∈ 𝔣 ∧
      IsTotallyPositive ((a * c : 𝓞 K) : K) ∧ span {c} = J * v.asIdeal}.Infinite :=
  (infinite_setOf_span_eq_mul_asIdeal_and_prime_absNorm h𝔣 ha0 ha hJ0 hJ).mono fun _ ↦ And.left

/-- **Dirichlet's theorem on primes in arithmetic progressions, over a number field.** Let `𝔣` be a
nonzero ideal of `𝓞 K` and `a ≠ 0` prime to `𝔣`. Infinitely many primes of `𝓞 K` are generated by
some `c ≡ a (mod 𝔣)` with the same sign as `a` at every real place. -/
theorem infinite_setOf_asIdeal_eq_span (h𝔣 : 𝔣 ≠ ⊥) (ha0 : a ≠ 0)
    (ha : IsCoprime (span {a}) 𝔣) :
    {v : HeightOneSpectrum (𝓞 K) | ∃ c : 𝓞 K, c - a ∈ 𝔣 ∧
      IsTotallyPositive ((a * c : 𝓞 K) : K) ∧ v.asIdeal = span {c}}.Infinite := by
  simpa [eq_comm] using infinite_setOf_span_eq_mul_asIdeal h𝔣 ha0 ha top_ne_bot
    (Ideal.isCoprime_iff_sup_eq.mpr (top_sup_eq 𝔣))

end NumberField

namespace TauCeti.ClassFieldTheory

/-- **Every ray class contains infinitely many primes of degree one.** The primes of prime
absolute norm in a given ray class form an infinite set. -/
theorem infinite_setOf_idealClass_eq_and_prime_absNorm {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (g : RayClassGroup 𝔪) :
    {v : HeightOneSpectrum (𝓞 K) |
      (∃ hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪, idealClass 𝔪 ⟨v.asIdeal, hv⟩ = g) ∧
        (Ideal.absNorm v.asIdeal).Prime}.Infinite := by
  -- If `J` has class `g⁻¹` and `J 𝔭 = (c)` with `c` in the ray, then `𝔭` has class `g`.
  obtain ⟨J, hJ⟩ := idealClass_surjective 𝔪 g⁻¹
  have hJ' := Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp J.property)
  refine (infinite_setOf_span_eq_mul_asIdeal_and_prime_absNorm 𝔪.finitePart_ne_bot one_ne_zero
    (Ideal.isCoprime_iff_sup_eq.mpr (by simp)) hJ'.1 (Ideal.isCoprime_iff_sup_eq.mpr hJ'.2)).mono ?_
  rintro v ⟨⟨c, hc1, hpos, hc⟩, hp⟩
  have hc0 : (c : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr <| by
    rw [Ne, ← Ideal.span_singleton_eq_bot, hc]
    exact mul_ne_zero hJ'.1 v.ne_bot
  have hx : IsCongrOne 𝔪 (Units.mk0 (c : K) hc0) := isCongrOne_of_sub_one_mem rfl hc1
    fun w _ ↦ by simpa using isTotallyPositive_iff.mp hpos w w.property
  have hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪 := Modulus.mem_integralIdealsPrimeTo.mpr
    (Modulus.isCoprimeTo_of_dvd_span_singleton (x := Units.mk0 (c : K) hc0) rfl
      (congruenceSubgroup_le_primeToSubgroup 𝔪 (mem_congruenceSubgroup.mpr hx))
      (hc ▸ dvd_mul_left _ _))
  have h := idealClass_mul_eq_one_of_span_eq_mul (I := J) (J := ⟨v.asIdeal, hv⟩) rfl hx hc
  exact ⟨⟨hv, (eq_of_inv_mul_eq_one (hJ ▸ h)).symm⟩, hp⟩

/-- **Every ray class contains infinitely many primes.** -/
theorem infinite_setOf_idealClass_eq {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (g : RayClassGroup 𝔪) :
    {v : HeightOneSpectrum (𝓞 K) |
      ∃ hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪, idealClass 𝔪 ⟨v.asIdeal, hv⟩ = g}.Infinite :=
  (infinite_setOf_idealClass_eq_and_prime_absNorm 𝔪 g).mono fun _ ↦ And.left

end TauCeti.ClassFieldTheory
