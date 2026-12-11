/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.ValuationClass

import Mathlib.Tactic.Simproc.Factors
import TauCeti.RingTheory.Localization.Away.Units

/-!
# Valuation classes of orders and the completion over `ℤ[1/Δ]`

For `Δ ≠ 0` the primes inverted in `ℤ[1/Δ]` are the prime factors of `Δ`: no prime is a unit of
`ℤ[1/1]`, while `2` is a unit of `ℤ[1/6]` and `5` is not. For `Δ = 1` there is a single valuation
tuple, its class is the set of all positive orders, and its idempotent is `1`. For `Δ = 6` the
class of the zero tuple is the set of orders prime to `6`: it contains `5` but neither `2` nor `3`,
so it tests both the `2`-adic and the `3`-adic valuation. `ℤ[1/12]` inverts the same primes as
`ℤ[1/6]`, and `Δ = 12` has the same class of the zero tuple as `Δ = 6`.

Over `ℤ[1/6]` the decomposition `ℤ[1/6][q]^{n > 0} ≃ ∏ a, ℤ[1/6][q]^{S_a}` keeps `q`, `q ^ 2` and
`1 - q` in every class. The idempotent `e_a` restricts to `1` on its own class and to `0` on every
other class; different idempotents are nonzero and have product `0`. Restriction to the orders
prime to `6` kills the nonzero idempotent of another class, so it is not injective. The completion
over the domain `ℤ[1/6]` has infinitely many idempotents and is not a domain.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- The primes inverted in `ℤ[1/Δ]`: no prime is a unit of `ℤ[1/1]`, while `2` is a unit of
`ℤ[1/6]` and `5` is not. -/
example : (∀ p : ℕ, p.Prime → ¬IsUnit (p : Localization.Away (1 : ℤ))) ∧
    IsUnit ((2 : ℕ) : Localization.Away (6 : ℤ)) ∧
      ¬IsUnit ((5 : ℕ) : Localization.Away (6 : ℤ)) := by
  refine ⟨fun p hp h ↦ ?_, ?_, fun h ↦ ?_⟩
  · simpa using (isUnit_natCast_localizationAway_iff (Δ := 1) one_ne_zero hp).1 h
  · exact (isUnit_natCast_localizationAway_iff (Δ := 6) (by norm_num) Nat.prime_two).2
      (Nat.mem_primeFactors.2 ⟨Nat.prime_two, by norm_num, by norm_num⟩)
  · exact absurd (Nat.dvd_of_mem_primeFactors
      ((isUnit_natCast_localizationAway_iff (Δ := 6) (by norm_num) (by norm_num)).1 h))
      (by decide)

/-- For `Δ = 1` there is a single valuation tuple, and its class is the set of all positive
orders. -/
example (a : (1 : ℕ).primeFactors → ℕ) :
    Subsingleton ((1 : ℕ).primeFactors → ℕ) ∧ valuationOrders 1 a = {n | 0 < n} :=
  ⟨⟨fun _ _ ↦ funext fun p ↦ absurd p.property (by simp)⟩, Set.ext fun _ ↦
    ⟨fun h ↦ (mem_valuationOrders.1 h).1,
      fun h ↦ mem_valuationOrders.2 ⟨h, fun p ↦ absurd p.property (by simp)⟩⟩⟩

/-- For `Δ = 1` the idempotent of the single class is `1`. -/
example {R : Type*} [CommRing R] (a : (1 : ℕ).primeFactors → ℕ) :
    (valuationOrdersEquiv (R := R) (by simp)).symm (Pi.single a 1) = 1 := by
  have : Subsingleton ((1 : ℕ).primeFactors → ℕ) :=
    ⟨fun _ _ ↦ funext fun p ↦ absurd p.property (by simp)⟩
  rw [← map_one (valuationOrdersEquiv (R := R) (Δ := 1) (by simp)).symm]
  congr 1
  funext b
  rw [Subsingleton.elim b a, Pi.single_eq_same, Pi.one_apply]

/-- For `Δ = 6` the class of the zero tuple is the set of orders prime to `6`: it contains `5`,
while `2` and `3` fail its `2`-adic and `3`-adic conditions. -/
example : 5 ∈ valuationOrders 6 0 ∧ 2 ∉ valuationOrders 6 0 ∧ 3 ∉ valuationOrders 6 0 := by
  simp only [mem_valuationOrders_zero (by norm_num : (6 : ℕ) ≠ 0)]
  decide

/-- `ℤ[1/12]` inverts the same primes as `ℤ[1/6]`, and `Δ = 12` has the same class of the zero
tuple as `Δ = 6`. -/
example :
    {p : ℕ | p.Prime ∧ IsUnit (p : Localization.Away (12 : ℤ))} =
        {p : ℕ | p.Prime ∧ IsUnit (p : Localization.Away (6 : ℤ))} ∧
      valuationOrders 12 0 = valuationOrders 6 0 := by
  have h : Nat.primeFactors 12 = Nat.primeFactors 6 := by
    simp only [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
    decide
  refine ⟨Set.ext fun p ↦ and_congr_right fun hp ↦ ?_, Set.ext fun n ↦ ?_⟩
  · have h12 := isUnit_natCast_localizationAway_iff (Δ := 12) (by norm_num) hp
    rw [h] at h12
    exact h12.trans (isUnit_natCast_localizationAway_iff (Δ := 6) (by norm_num) hp).symm
  · rw [mem_valuationOrders_zero (Δ := 12) (by norm_num),
      mem_valuationOrders_zero (Δ := 6) (by norm_num)]
    -- `6 ∣ 12 ∣ 6 ^ 2`, so an order is prime to `12` exactly when it is prime to `6`.
    exact and_congr_right fun _ ↦ ⟨fun h ↦ h.coprime_dvd_right (by norm_num),
      fun h ↦ (h.pow_right 2).coprime_dvd_right (by norm_num)⟩

/-- Over `ℤ[1/6]` the decomposition into valuation classes keeps `q`, `q ^ 2` and `1 - q` in every
class. -/
example (a : (6 : ℕ).primeFactors → ℕ) :
    valuationOrdersEquiv (isUnit_natCast_localizationAway_self 6)
        (fromPoly (Localization.Away (6 : ℤ)) _ X) a = fromPoly _ _ X ∧
      valuationOrdersEquiv (isUnit_natCast_localizationAway_self 6)
          (fromPoly (Localization.Away (6 : ℤ)) _ (X ^ 2)) a = fromPoly _ _ (X ^ 2) ∧
      valuationOrdersEquiv (isUnit_natCast_localizationAway_self 6)
          (fromPoly (Localization.Away (6 : ℤ)) _ (1 - X)) a = fromPoly _ _ (1 - X) := by
  simp

/-- Over `ℤ[1/6]` the idempotent `e_a` restricts to `1` on its own class and to `0` on every other
class. -/
example (a b : (6 : ℕ).primeFactors → ℕ) (hab : b ≠ a) :
    restrict _ (valuationOrders_subset a)
        ((valuationOrdersEquiv (isUnit_natCast_localizationAway_self 6)).symm (Pi.single a 1)) = 1 ∧
      restrict _ (valuationOrders_subset b)
        ((valuationOrdersEquiv (isUnit_natCast_localizationAway_self 6)).symm (Pi.single a 1)) =
          0 := by
  simp [Pi.single_eq_of_ne hab]

/-- Over `ℤ[1/6]` the idempotents of different classes are nonzero and have product `0`. -/
example (a b : (6 : ℕ).primeFactors → ℕ) (hab : a ≠ b) :
    (valuationOrdersEquiv (isUnit_natCast_localizationAway_self 6)).symm (Pi.single a 1) ≠ 0 ∧
      (valuationOrdersEquiv (isUnit_natCast_localizationAway_self 6)).symm (Pi.single a 1) *
        (valuationOrdersEquiv (isUnit_natCast_localizationAway_self 6)).symm (Pi.single b 1) = 0 :=
  have : IsDomain (Localization.Away (6 : ℤ)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num))
  have h6 := isUnit_natCast_localizationAway_self 6
  ⟨valuationOrdersEquiv_symm_single_ne_zero h6 a,
    (orthogonalIdempotents_valuationOrdersEquiv_symm_single h6).ortho hab⟩

/-- Over `ℤ[1/6]`, restriction to the orders prime to `6` kills the nonzero idempotent of another
class, so it is not injective. -/
example : ¬Function.Injective
    (restrict (Localization.Away (6 : ℤ)) (valuationOrders_subset (Δ := 6) 0)) := by
  have : Nonempty (Nat.primeFactors 6) :=
    ⟨⟨2, Nat.mem_primeFactors.2 ⟨Nat.prime_two, by norm_num, by norm_num⟩⟩⟩
  have : IsDomain (Localization.Away (6 : ℤ)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num))
  intro h
  refine valuationOrdersEquiv_symm_single_ne_zero (isUnit_natCast_localizationAway_self 6) 1 (h ?_)
  rw [restrict_valuationOrdersEquiv_symm, map_zero, Pi.single_eq_of_ne zero_ne_one]

/-- `ℤ[1/6]` is a domain, but its completion at the positive orders has infinitely many
idempotents and is not a domain. -/
example : IsDomain (Localization.Away (6 : ℤ)) ∧
    {x : CycloCompletion (Localization.Away (6 : ℤ)) {n | 0 < n} | IsIdempotentElem x}.Infinite ∧
      ¬IsDomain (CycloCompletion (Localization.Away (6 : ℤ)) {n | 0 < n}) :=
  have : IsDomain (Localization.Away (6 : ℤ)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num))
  have h6 := isUnit_natCast_localizationAway_self 6
  ⟨this, infinite_setOf_isIdempotentElem h6 (by norm_num), not_isDomain_of_isUnit h6 (by norm_num)⟩

end TauCeti.Examples
