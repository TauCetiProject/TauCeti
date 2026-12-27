/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HabiroRing
import TauCeti.NumberTheory.Chebotarev.Kronecker
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Constant families in the Habiro ring of a number field

Let `K` be a number field, `Δ` an integer divisible by the discriminant of `K`, and
`R = (𝓞 K)[1/Δ]`. The constant family of an element `a` of `R` belongs to the Habiro ring of `K`
exactly when `a` lies in `ℤ[1/Δ]`. So the constant families make the Habiro ring an algebra over
`ℤ[1/Δ]`, but not over `R` unless `R = ℤ[1/Δ]`.

If the constant family of `a` satisfies the gluing equations, then the Frobenius of the `p`-adic
completion of `R` fixes `a` for every prime `p`, and hence `a ^ p ≡ a` modulo `p`. After
multiplication by a power of `Δ` we may assume that `a` is an algebraic integer. Its reduction at
every prime not containing `Δ` is then fixed by the Frobenius, so by Kronecker's theorem
(`NumberField.RingOfIntegers.exists_intCast_eq_of_eventually_pow_sub_mem`) it is a rational integer.

## Main definitions

* `NumberField.habiroRing.constAlgebra R A hΔ`: the `A`-algebra structure on the Habiro ring of `K`
  given by the constant families, for example for `A = ℤ[1/Δ]`.

## Main results

* `NumberField.algebraMap_mem_habiroRing_iff`: the constant families in the Habiro ring of `K`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.4, footnote 1, p. 6.
-/

public section

open Ideal TauCeti

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The `A`-algebra structure on the Habiro ring of `K` given by the constant families, for a ring
`A` that is epi over `ℤ`, in particular for `A = ℤ[1/Δ]`. It is not an instance, as for `A = ℤ`
there is already the canonical `ℤ`-algebra structure. -/
@[implicit_reducible]
noncomputable def habiroRing.constAlgebra {Δ : ℤ} (R : Type*) [CommRing R] [Algebra (𝓞 K) R]
    (A : Type*) [CommRing A] [Algebra.IsEpi ℤ A] [Algebra A R] (hΔ : discr K ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R] : Algebra A (habiroRing R hΔ) :=
  haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  (((algebraMap R (TaylorProduct R)).comp (algebraMap A R)).codRestrict _ fun a ↦ by
    rw [habiroRing_eq_arithmeticHabiroRing]
    exact algebraMap_algebraMap_mem_arithmeticHabiroRing a).toAlgebra

/-- The structure map of `constAlgebra` sends `a` to the constant family of the image of `a`. -/
@[simp]
theorem habiroRing.coe_algebraMap_constAlgebra {Δ : ℤ} (R : Type*) [CommRing R] [Algebra (𝓞 K) R]
    (A : Type*) [CommRing A] [Algebra.IsEpi ℤ A] [Algebra A R] (hΔ : discr K ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R] (a : A) :
    letI := constAlgebra R A hΔ
    (algebraMap A (habiroRing R hΔ) a : TaylorProduct R) = algebraMap R _ (algebraMap A R a) :=
  (rfl)

/-- **Constant families.** Let `K` be a number field and `R = (𝓞 K)[1/Δ]`. The constant family of
`a : R` belongs to the Habiro ring of `K` exactly when `a` comes from `A = ℤ[1/Δ]`. -/
theorem algebraMap_mem_habiroRing_iff {Δ : ℤ} {R : Type*} [CommRing R] [Algebra (𝓞 K) R]
    (A : Type*) [CommRing A] [IsLocalization.Away Δ A] [Algebra A R]
    (hΔ : discr K ∣ Δ) [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R] {a : R} :
    algebraMap R (TaylorProduct R) a ∈ habiroRing R hΔ ↔ a ∈ (algebraMap A R).range := by
  have := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  have : Algebra.IsEpi ℤ A := IsLocalization.isEpi (.powers Δ) A
  rw [habiroRing_eq_arithmeticHabiroRing]
  refine ⟨fun ha ↦ ?_, ?_⟩
  swap
  · rintro ⟨a, rfl⟩
    exact algebraMap_algebraMap_mem_arithmeticHabiroRing a
  rcases eq_or_ne Δ 0 with rfl | hΔ0
  · have : Subsingleton R :=
      IsLocalization.subsingleton (M := .powers (algebraMap ℤ (𝓞 K) 0)) ⟨1, by simp⟩
    exact ⟨0, Subsingleton.elim _ _⟩
  -- Clear denominators: `x = Δ ^ k * a` is an algebraic integer whose constant family glues.
  obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (.powers (algebraMap ℤ (𝓞 K) Δ)) a
  have hxa : algebraMap R (TaylorProduct R) (algebraMap (𝓞 K) R x) ∈ arithmeticHabiroRing R := by
    rw [← hx, map_mul]
    simpa using mul_mem ha (pow_mem (intCast_mem (arithmeticHabiroRing R) Δ) k)
  -- At every prime `Q` not containing `Δ` the reduction of `x` is fixed by the Frobenius.
  obtain ⟨n, rfl⟩ := RingOfIntegers.exists_intCast_eq_of_eventually_pow_sub_mem x <| by
    filter_upwards [(finite_setOf_mem_asIdeal
      (Int.cast_ne_zero.mpr hΔ0 : (Δ : 𝓞 K) ≠ 0)).eventually_cofinite_notMem] with Q hΔQ
    have := Fact.mk (CharP.prime_ringChar (𝓞 K ⧸ Q.asIdeal))
    set p := ringChar (𝓞 K ⧸ Q.asIdeal) with hp
    have hpQ : (p : 𝓞 K) ∈ Q.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, hp, ringChar.Nat.cast_ringChar]
    have h : algebraMap (𝓞 K) R (x ^ p - x) ∈ Q.asIdeal.map (algebraMap (𝓞 K) R) := by
      rw [map_sub, map_pow]
      refine span_singleton_le_iff_mem _ |>.mpr ?_
        (pow_sub_self_mem_of_algebraMap_mem_arithmeticHabiroRing hxa p)
      simpa using mem_map_of_mem (algebraMap (𝓞 K) R) hpQ
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (.powers (algebraMap ℤ (𝓞 K) Δ)) R Q.asIdeal _).mp h
    exact (Q.isPrime.mem_or_mem hj).resolve_left fun hj ↦
      hΔQ (by simpa using Q.isPrime.mem_of_pow_mem _ hj)
  -- So `a = n / Δ ^ k`.
  let s : Submonoid.powers Δ := ⟨Δ ^ k, k, rfl⟩
  refine ⟨IsLocalization.mk' A n s, (IsLocalization.map_units R _).mul_right_cancel
    (Eq.trans ?_ hx.symm)⟩
  simpa [s] using congr(algebraMap A R $(IsLocalization.mk'_spec A n s))

end NumberField
