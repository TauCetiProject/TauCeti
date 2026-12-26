/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LcmUpto
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Wild
import TauCeti.NumberTheory.RamificationInertia.Tower
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Extensions of bounded degree unramified outside a finite set

Let `K` be a number field and `S` a finite set of finite places of `K`. This file proves Hermite's
finiteness theorem (often called the Hermite–Minkowski theorem) in the form used for Galois
cohomology unramified outside `S`: inside any field `A` containing `K`, there are only finitely
many extensions `L / K` of degree at most `d` whose ramified places all lie in `S`. Finiteness
theorems for Galois cohomology groups unramified outside `S`, such as the finiteness of Selmer
groups over number fields, reduce to this statement.

The proof bounds the discriminant and applies Hermite's theorem
`NumberField.finite_of_discr_bdd`. The bound comes from the different. At a prime `P` of `𝓞 L`
with ramification index `e` over `K`, the wild bound says the different exponent is at most
`e - 1 + v_P(e)`, and `e ≤ [L : K]`. Put `M(n) = lcm(1, …, n)`.
Then `e` divides `M([L : K])`, and `v_P(𝔭) = e` for the prime `𝔭` of `K` below `P`. So the
different divides `M([L : K]) · ∏ 𝔭`, the product over the ramified primes of `K`. Taking norms,
for any `d ≥ [L : K]` and any finite set `S` containing these primes we have

  `|d_L| ∣ (N(M(d) · ∏ 𝔭 ∈ S, 𝔭) · |d_K|) ^ [L : K]`.

## Main results

* `TauCeti.NumberField.differentIdeal_dvd_map_span_lcmUpto_mul_prod_ramifiedSupport`: the
  different of `L / K` divides `M([L : K])` times the product of the ramified primes of `K`.
* `natAbs_discr_dvd_absNorm_lcmUpto_mul_prod_mul_natAbs_discr_pow` (in
  `TauCeti.NumberField`): the resulting divisibility of the absolute discriminant of `L`.
* `TauCeti.NumberField.finite_of_finrank_le_of_ramifiedSupport_subset`: there are finitely many
  extensions of `K` in `A` of degree at most `d` and ramified only at places in `S`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter III, §2.
-/

public section

open scoped NumberField
open IsDedekindDomain Module NumberField

namespace TauCeti.NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The different divides `M([L : K])` times the product of the ramified primes.** The different
of `L / K` divides the extension to `𝓞 L` of `M([L : K]) · ∏ 𝔭`, where `M(n) = lcm(1, …, n)`
and `𝔭` runs over the primes of `𝓞 K` ramified in `L`. -/
theorem differentIdeal_dvd_map_span_lcmUpto_mul_prod_ramifiedSupport :
    differentIdeal (𝓞 K) (𝓞 L) ∣
      (Ideal.span {((finrank K L).lcmUpto : 𝓞 K)} *
        ∏ v ∈ ramifiedSupport K L, v.asIdeal).map (algebraMap (𝓞 K) (𝓞 L)) := by
  classical
  set n := finrank K L
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_natCast,
    UniqueFactorizationMonoid.dvd_iff_emultiplicity_le differentIdeal_ne_bot]
  intro P hP
  have : P.IsPrime := Ideal.isPrime_of_prime hP
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, inferInstance, hP.ne_zero⟩
  let v := w.under (𝓞 K)
  have : P.LiesOver v.asIdeal := ⟨rfl⟩
  rw [(FiniteMultiplicity.of_prime_left hP differentIdeal_ne_bot).emultiplicity_eq_multiplicity,
    emultiplicity_mul hP, add_comm (emultiplicity P _)]
  by_cases hv : v ∈ ramifiedSupport K L
  · set e := P.ramificationIdx (𝓞 K) with he
    have hen : e ≤ n := by
      have := RamificationInertia.ramificationIdx_le_finrank (𝓞 K) P
      rwa [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at this
    have hwild : multiplicity P (differentIdeal (𝓞 K) (𝓞 L)) ≤
        e - 1 + multiplicity P (Ideal.span {((e : ℕ) : 𝓞 L)}) :=
      HeightOneSpectrum.multiplicity_differentIdeal_le_ramificationIdx_sub_one_add_multiplicity_span
        v w
    refine (Nat.cast_le.mpr hwild).trans ?_
    rw [Nat.cast_add]
    apply add_le_add
    · -- The factor below P contributes e to the multiplicity of the mapped product.
      refine (Nat.cast_le.mpr (Nat.sub_le e 1)).trans ?_
      rw [he, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal P
        (Ideal.map_ne_bot_of_ne_bot v.ne_bot)]
      refine multiplicity_le_emultiplicity.trans (emultiplicity_le_emultiplicity_of_dvd_right ?_)
      exact Ideal.dvd_iff_le.mpr (Ideal.map_mono (Ideal.prod_le_inf.trans
        (Finset.inf_le (f := HeightOneSpectrum.asIdeal) hv)))
    · refine multiplicity_le_emultiplicity.trans (emultiplicity_le_emultiplicity_of_dvd_right ?_)
      rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd]
      exact Nat.cast_dvd_cast (Nat.dvd_lcmUpto (P.ramificationIdx_pos (𝓞 K)) hen)
  · rw [multiplicity_eq_zero_of_not_dvd
      (not_dvd_differentIdeal_iff.mpr (isUnramifiedAway_ramifiedSupport v hv P)), Nat.cast_zero]
    exact zero_le

/-- If `[L : K] ≤ d` and every ramified prime belongs to `S`, the absolute discriminant of `L`
divides `(N(lcm(1, …, d) · ∏ 𝔭 ∈ S, 𝔭) · |d_K|) ^ [L : K]`. -/
theorem natAbs_discr_dvd_absNorm_lcmUpto_mul_prod_mul_natAbs_discr_pow
    {d : ℕ} (hd : finrank K L ≤ d) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ramifiedSupport K L ⊆ S) :
    (discr L).natAbs ∣
      (Ideal.absNorm (Ideal.span {(d.lcmUpto : 𝓞 K)} * ∏ v ∈ S, v.asIdeal) *
        (discr K).natAbs) ^ finrank K L := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L), mul_pow]
  refine mul_dvd_mul_right ?_ _
  have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd
    (differentIdeal_dvd_map_span_lcmUpto_mul_prod_ramifiedSupport (K := K) (L := L)))
  rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at h
  refine h.trans (pow_dvd_pow_of_dvd (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd ?_)) _)
  refine mul_dvd_mul ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hS)
  rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  exact Nat.cast_dvd_cast (Nat.lcmUpto_dvd_lcmUpto hd)

/-- **Hermite's theorem: finitely many extensions of bounded degree are unramified outside a finite
set.** Inside a field `A` containing the number field `K`, only finitely many finite extensions
`L / K` have degree at most `d` and are ramified only at places in the finite set `S`. -/
theorem finite_of_finrank_le_of_ramifiedSupport_subset (A : Type*) [Field A] [Algebra K A]
    (d : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    {L : {F : IntermediateField K A // FiniteDimensional K F} |
      haveI : NumberField L := haveI := L.property; NumberField.of_module_finite K L
      finrank K L ≤ d ∧ ramifiedSupport K L ⊆ S}.Finite := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  set B := Ideal.absNorm (Ideal.span {(d.lcmUpto : 𝓞 K)} * ∏ v ∈ S, v.asIdeal) *
    (discr K).natAbs
  have hB : 0 < B := by
    refine Nat.mul_pos (Nat.pos_of_ne_zero ?_) (Int.natAbs_pos.mpr (discr_ne_zero K))
    rw [Ne, Ideal.absNorm_eq_zero_iff, ← Ideal.zero_eq_bot, mul_eq_zero, not_or,
      Finset.prod_eq_zero_iff, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact ⟨by exact_mod_cast d.lcmUpto_ne_zero, fun ⟨v, _, hv⟩ ↦ v.ne_bot hv⟩
  let φ : {F : IntermediateField K A // FiniteDimensional K F} →
      {F : IntermediateField ℚ A // FiniteDimensional ℚ F} := fun L ↦
    ⟨L.val.restrictScalars ℚ, haveI := L.property; (NumberField.of_module_finite K
        L.val).to_finiteDimensional⟩
  have hφ : Function.Injective φ := fun L₁ L₂ h ↦
    Subtype.ext (IntermediateField.restrictScalars_injective ℚ (congrArg Subtype.val h))
  refine ((finite_of_discr_bdd A (B ^ d)).preimage hφ.injOn).subset ?_
  rintro ⟨L, hL⟩ ⟨hd, hS⟩
  have : NumberField L := NumberField.of_module_finite K L
  -- `L.restrictScalars ℚ` and `L` have the same underlying subfield of `A`
  let e : L.restrictScalars ℚ ≃+* L :=
    .subfieldCongr (IntermediateField.restrictScalars_toSubfield ℚ)
  have : NumberField (L.restrictScalars ℚ) := @NumberField.mk _ _ inferInstance (φ ⟨L, hL⟩).property
  rw [Set.mem_preimage, Set.mem_ofPred_eq, discr_eq_discr_of_ringEquiv _ e, Int.abs_eq_natAbs,
    Nat.cast_le]
  exact (Nat.le_of_dvd (pow_pos hB _)
    (natAbs_discr_dvd_absNorm_lcmUpto_mul_prod_mul_natAbs_discr_pow hd hS)).trans
      (Nat.pow_le_pow_right hB hd)

end TauCeti.NumberField
