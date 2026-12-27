/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HabiroRing
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

/-!
# Constant families in the Habiro ring of a number field

Let `K` be a number field, `Δ` an integer divisible by the discriminant of `K`, and
`R = (𝓞 K)[1/Δ]`. The constant family of an element `a` of `R` belongs to the Habiro ring of `K`
exactly when `a` lies in `ℤ[1/Δ]`. So the constant families make the Habiro ring an algebra over
`ℤ[1/Δ]`, but not over `R` unless `R = ℤ[1/Δ]`.

If the constant family of `a` satisfies the gluing equations, then the Frobenius of the `p`-adic
completion of `R` fixes `a` for every prime `p`, and hence `a ^ p ≡ a` modulo `p`. After
multiplication by a power of `Δ` we may assume that `a` is an algebraic integer. Then it is fixed by
the Frobenius elements, in a Galois closure of `K`, at all primes not dividing `Δ`, and by
Chebotarev's theorem it is a rational integer.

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
  obtain ⟨n, rfl⟩ := Chebotarev.mem_range_algebraMap_int_of_forall_pow_sub_self_mem hΔ0 (x := x)
    fun p _ Q _ hpQ hΔQ ↦ by
    have h : algebraMap (𝓞 K) R (x ^ p - x) ∈ Q.map (algebraMap (𝓞 K) R) := by
      rw [map_sub, map_pow]
      refine span_singleton_le_iff_mem _ |>.mpr ?_
        (pow_sub_self_mem_of_algebraMap_mem_arithmeticHabiroRing hxa p)
      simpa using mem_map_of_mem (algebraMap (𝓞 K) R) hpQ
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers (algebraMap ℤ (𝓞 K) Δ)) R Q _).mp h
    exact (IsPrime.mem_or_mem ‹_› hj).resolve_left fun hj ↦
      hΔQ (by simpa using IsPrime.mem_of_pow_mem ‹_› _ hj)
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := A) Δ
  refine ⟨n * ↑(u⁻¹ ^ k), ((u ^ k).isUnit.map (algebraMap A R)).mul_right_cancel ?_⟩
  rw [← map_mul, mul_assoc, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow]
  simpa [hu] using hx.symm

end NumberField
