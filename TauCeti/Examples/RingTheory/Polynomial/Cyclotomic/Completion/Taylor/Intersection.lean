/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Intersection
import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Image
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Localization.Away.FractionRing
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective

/-!
# Checks for the Habiro ring as an intersection in `ℤ⟦q - 1⟧`

A power series over `ℤ` is the expansion at `1` of an element of the Habiro ring exactly when it is,
for every `N > 0`, that of an element of the completion at the divisors of `N`. The inverse
`∑ (q - 1) ^ k` of `2 - q` is an expansion for `N = 1`, but not for `N = 2`, as the value of `2 - q`
at `-1` is three. The theorem also applies at the roots of `Φ₄` in the Gaussian integers, and over
`ℤ[1/Δ]` at the roots of `Φ_m` for every `m > 0`.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Membership in the image of the Habiro ring in `ℤ⟦X⟧`, `X = q - 1`, is checked on the divisor
completions. -/
example (f : PowerSeries ℤ) :
    (∃ x, taylorAt (R := ℤ) (S := {n | 0 < n}) (n := 1) Nat.one_pos (1 : ℤ) (by simp) x = f) ↔
      ∀ N : ℕ+, ∃ x, taylorAt (R := ℤ) (S := ((N : ℕ).divisors : Set ℕ)) (n := 1)
        (Nat.one_mem_divisors.2 N.ne_zero) (1 : ℤ) (by simp) x = f := by
  have h := congrArg (f ∈ ·) range_taylorAt_one_int_eq_iInf
  simpa [Algebra.mem_iInf] using h

/-- The series `∑ X ^ k` is the expansion of an element of the completion at the order `1`. -/
example : PowerSeries.mk 1 ∈
    (taylorAt (R := ℤ) (S := {1}) (Set.mem_singleton 1) (1 : ℤ) (by simp)).range := by
  have hu : IsUnit (fromPoly ℤ {1} (2 - X)) := by
    refine isUnit_fromPoly_iff_forall_isCoprime.2 ?_
    rintro n rfl
    exact ⟨1, 1, by rw [cyclotomic_one]; ring⟩
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  refine ⟨y, ?_⟩
  have h := congrArg (taylorAt (Set.mem_singleton 1) (1 : ℤ) (by simp)) hy
  simp only [map_mul, map_one, taylorAt_two_sub_X] at h
  exact (left_inv_eq_right_inv (PowerSeries.mk_one_mul_one_sub_eq_one ℤ) h).symm

/-- The series `∑ X ^ k` is not the expansion of an element of the completion at the divisors of
`2`: the value of `2 - q` at the root `-1` of `Φ₂` is three, not a unit. -/
example : PowerSeries.mk 1 ∉
    (taylorAt (R := ℤ) (S := ((2 : ℕ).divisors : Set ℕ)) (n := 1) (by simp) (1 : ℤ)
      (by simp)).range := by
  rintro ⟨x, hx⟩
  have hinj : Function.Injective (taylorAt (R := ℤ) (S := ((2 : ℕ).divisors : Set ℕ)) (n := 1)
      (by simp) (1 : ℤ) (by simp)) :=
    taylorAt_injective ((isCycloAdjConnected_divisors_iff two_ne_zero).2 fun p hp ↦
        (Nat.prime_of_mem_primeFactors hp).isHausdorff_int_span_singleton) _
      (fun _ hp _ _ ↦ hp.isHausdorff_int_span_singleton) _
  have h1 : x * fromPoly ℤ _ (2 - X) = 1 := hinj <| by
    simp only [map_mul, map_one, taylorAt_two_sub_X]
    exact (congrArg (· * _) hx).trans (PowerSeries.mk_one_mul_one_sub_eq_one ℤ)
  have h2 := (IsUnit.of_mul_eq_one_right _ h1).map
    (evalRoot (S := ((2 : ℕ).divisors : Set ℕ)) (n := 2) (by simp) (-1 : ℤ) (by simp))
  norm_num [evalRoot_fromPoly, Int.isUnit_iff] at h2

/-- The theorem at a root `ζ` (`i` or `-i`) of `Φ₄` in the Gaussian integers. -/
example {ζ : GaussianInt} (h : aeval ζ (cyclotomic 4 ℤ) = 0) :
    (taylorAt (S := {n | 0 < n}) (n := 4) (by simp) ζ h).range =
      ⨅ N : {N : ℕ // 4 ∈ (N.divisors : Set ℕ)}, (taylorAt N.property ζ h).range :=
  range_taylorAt_pos_eq_iInf (fun _ hp ↦ .inr hp.isHausdorff_int_span_singleton) _
    (fun _ hp _ _ ↦ hp.isHausdorff_int_span_singleton) h

/-- The theorem over `ℤ[1/2]` at a root of `Φ₆`: the prime `2` is invertible, but the ring only
has to be separated for the prime divisor `3` of `6`, as `4` does not divide `6`. -/
example {B : Type*} [CommRing B] [Algebra (Localization.Away ((2 : ℕ) : ℤ)) B]
    [FaithfulSMul (Localization.Away ((2 : ℕ) : ℤ)) B] {ζ : B}
    (h : aeval ζ (cyclotomic 6 (Localization.Away ((2 : ℕ) : ℤ))) = 0) :
    (taylorAt (S := {n | 0 < n}) (n := 6) (by simp) ζ h).range =
      ⨅ N : {N : ℕ // 6 ∈ (N.divisors : Set ℕ)}, (taylorAt N.property ζ h).range := by
  have := Localization.Away.isDomain (x := ((2 : ℕ) : ℤ)) (by norm_num)
  refine range_taylorAt_pos_eq_iInf
    (fun _ _ ↦ (em _).imp_right isHausdorff_span_singleton_iff_not_isUnit.2) _
    (fun p hp _ h2 ↦
      (isHausdorff_span_natCast_localizationAway_iff two_ne_zero hp).2 fun hp2 ↦ ?_) h
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hp2
  revert h2
  decide

/-- Over `ℤ[1/Δ]`, the intersection formula holds at a root of `Φ_m` for every `m > 0`, also when
`Δ` and `m` have common prime factors: as `Φ_m` is irreducible over `ℚ`, the expansion of the
completion at the order `m` is injective without separation. -/
example {Δ m : ℕ} (hΔ : Δ ≠ 0) (hm : 0 < m) {B : Type*} [CommRing B]
    [Algebra (Localization.Away (Δ : ℤ)) B] [FaithfulSMul (Localization.Away (Δ : ℤ)) B] {ζ : B}
    (h : aeval ζ (cyclotomic m (Localization.Away (Δ : ℤ))) = 0) :
    (taylorAt (S := {n | 0 < n}) hm ζ h).range =
      ⨅ N : {N : ℕ // m ∈ (N.divisors : Set ℕ)}, (taylorAt N.property ζ h).range := by
  have hΔ' : (Δ : ℤ) ≠ 0 := by exact_mod_cast hΔ
  have := Localization.Away.isDomain hΔ'
  let := Localization.Away.algebraOfIsFractionRing ℚ (mem_nonZeroDivisors_of_ne_zero hΔ')
  have := Localization.Away.isFractionRing ℚ (mem_nonZeroDivisors_of_ne_zero hΔ')
  exact range_taylorAt_pos_eq_iInf_of_injective
    (fun _ _ ↦ (em _).imp_right isHausdorff_span_singleton_iff_not_isUnit.2) hm h
    (taylorAt_injective_of_irreducible (Relation.isChainConnectedOn_singleton m) _
      (cyclotomic.irreducible_rat hm) h)

end TauCeti.Examples
