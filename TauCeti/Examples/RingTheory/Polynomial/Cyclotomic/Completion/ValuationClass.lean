/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.ValuationClass
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Simproc.Factors
import TauCeti.RingTheory.Localization.Int
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality

/-!
# Valuation classes of orders and the completion over `ℤ[1/Δ]`

For `Δ ≠ 0` the primes inverted in `ℤ[1/Δ]` are the prime factors of `Δ`: no prime is a unit of
`ℤ[1/1]`, while `2` is a unit of `ℤ[1/6]` and `5` is not. For `Δ = 1` there is a single valuation
tuple, its class is the set of all positive orders, and its idempotent is `1`. For `Δ = 6` the
class of the zero tuple is the set of orders prime to `6`: it contains `5` but neither `2` nor `3`,
so it tests both the `2`-adic and the `3`-adic valuation. `ℤ[1/12]` inverts the same primes as
`ℤ[1/6]`, and `Δ = 12` has the same class of the zero tuple as `Δ = 6`.

Over a ring in which `2` is invertible, such as `ℤ[1/2]`, the projector `e_0` onto the odd orders
is `(3 + 2q - q²) / 4` modulo `P_2` and `(7 + 2q - q² + q³ - 2q⁴ + q⁵) / 8` modulo `P_3`. These
representatives are idempotent, the second reduces to the first, and both are zero modulo `Φ₂`.
The first is one modulo `Φ₁²` and the second one modulo `Φ₁³ Φ₃`. The complementary projector
`1 - e_0` has value one at `-1`, but the Taylor expansion at one and the restriction to the order
one, both injective over `ℤ`, kill it.
Over `𝔽_2`, where `3` is a unit, the projector onto the orders prime to `3` is `q⁵ + q + 1` modulo
`P_3`: one modulo `(q + 1)⁴`, zero modulo `Φ₃`, and idempotent.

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

/-- `P_3 = Φ₁³ Φ₂ Φ₃`: the index `factorialIndex R 3` factors into the cyclotomic polynomials of its
orders. The coordinate checks below and in the localization checks split it into two coprime
factors. -/
theorem coe_factorialIndex_three {R : Type*} [CommRing R] :
    (factorialIndex R 3 : R[X]) = cyclotomic 1 R ^ 3 * (cyclotomic 2 R * cyclotomic 3 R) := by
  rw [coe_factorialIndex, neg_one_pow_mul_factorialPoly_eq_prod_cyclotomic,
    show Finset.Ioc 0 3 = {1, 2, 3} by decide,
    Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
  norm_num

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

section Projectors

open PolyFamilyLimit

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Over a ring in which `2` is invertible, such as `ℤ[1/2]`, the projector `e_0` onto the odd
orders is `(3 + 2q - q²) / 4` modulo `P_2 = (1 - q)(1 - q²)`. -/
example :
    proj (factorialIndex R 2) ((valuationOrdersEquiv (R := R) (Δ := 2)
        (by simpa using isUnit_of_invertible (2 : R))).symm (Pi.single 0 1)) =
      AdjoinRoot.mk _ (C (⅟2 : R) ^ 2 * (3 + 2 * X - X ^ 2)) := by
  have h2 : IsUnit ((2 : ℕ) : R) := by simpa using isUnit_of_invertible (2 : R)
  have hc : (fun p : (2 : ℕ).primeFactors ↦ (2 : ℕ).factorization p) ≠ 0 := fun h ↦ by
    simpa [Nat.prime_two.factorization_self] using congrFun h ⟨2, by simp [Nat.prime_two]⟩
  have h2C : (2 : R[X]) * C ⅟2 = 1 := by rw [← C_ofNat, ← C_mul, mul_invOf_self, C_1]
  have h2' := mem_valuationOrders_factorization (Δ := 2) two_pos
  refine (proj_eq_proj_of_isCoprime (f := ⟨cyclotomic 1 R ^ 2, cyclotomic_pow_mem_cycloIndex
    (S := {n | 0 < n}) (by simp) 2⟩) (g := ⟨cyclotomic 2 R, cyclotomic_mem_cycloIndex
    (S := {n | 0 < n}) (by simp)⟩) (dvd_of_eq ?_) ?_ ?_ ?_).trans (proj_fromPoly _ _)
  · rw [coe_factorialIndex, neg_one_pow_mul_factorialPoly_eq_prod_cyclotomic,
      show Finset.Ioc 0 2 = {1, 2} by decide, Finset.prod_pair (by norm_num : (1 : ℕ) ≠ 2)]
    norm_num
  · exact (isCoprime_cyclotomic_of_mem_valuationOrders h2 hc.symm (by simp) h2').pow_left
  · rw [proj_fromPoly, ← proj_mk_restrict (valuationOrders_subset 0)
      (cyclotomic_pow_mem_cycloIndex (by simp : (1 : ℕ) ∈ valuationOrders 2 0) 2),
      restrict_valuationOrdersEquiv_symm, Pi.single_eq_same, map_one, eq_comm,
      ← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk]
    exact ⟨-C ⅟2 ^ 2, by
      dsimp only; rw [cyclotomic_one]; linear_combination (2 * C (⅟2 : R) + 1) * h2C⟩
  · rw [proj_fromPoly, ← proj_mk_restrict (valuationOrders_subset _)
      (cyclotomic_mem_cycloIndex h2'), restrict_valuationOrdersEquiv_symm, Pi.single_eq_of_ne hc,
      map_zero, eq_comm, AdjoinRoot.mk_eq_zero]
    exact ⟨C ⅟2 ^ 2 * (3 - X), by dsimp only; rw [cyclotomic_two]; ring⟩

/-- Modulo `P_3`, the odd-order projector `e_0` is `(7 + 2q - q² + q³ - 2q⁴ + q⁵) / 8`. -/
example :
    proj (factorialIndex R 3) ((valuationOrdersEquiv (R := R) (Δ := 2)
        (by simpa using isUnit_of_invertible (2 : R))).symm (Pi.single 0 1)) =
      AdjoinRoot.mk _ (C (⅟2 : R) ^ 3 * (7 + 2 * X - X ^ 2 + X ^ 3 - 2 * X ^ 4 + X ^ 5)) := by
  have h2 : IsUnit ((2 : ℕ) : R) := by simpa using isUnit_of_invertible (2 : R)
  have hc : (fun p : (2 : ℕ).primeFactors ↦ (2 : ℕ).factorization p) ≠ 0 := fun h ↦ by
    simpa [Nat.prime_two.factorization_self] using congrFun h ⟨2, by simp [Nat.prime_two]⟩
  have h2C : (2 : R[X]) * C ⅟2 = 1 := by rw [← C_ofNat, ← C_mul, mul_invOf_self, C_1]
  have h1 : (1 : ℕ) ∈ valuationOrders 2 0 := by simp
  have h3 : (3 : ℕ) ∈ valuationOrders 2 0 :=
    (mem_valuationOrders_zero two_ne_zero).2 ⟨by norm_num, by decide⟩
  have h2' := mem_valuationOrders_factorization (Δ := 2) two_pos
  refine (proj_eq_proj_of_isCoprime (f := ⟨cyclotomic 1 R ^ 3 * cyclotomic 3 R, mul_mem
    (cyclotomic_pow_mem_cycloIndex (S := {n | 0 < n}) (by simp) 3)
    (cyclotomic_mem_cycloIndex (S := {n | 0 < n}) (by simp))⟩)
    (g := ⟨cyclotomic 2 R, cyclotomic_mem_cycloIndex (S := {n | 0 < n}) (by simp)⟩)
    (dvd_of_eq ?_) ?_ ?_ ?_).trans (proj_fromPoly _ _)
  · rw [coe_factorialIndex_three (R := R)]
    ring
  · exact ((isCoprime_cyclotomic_of_mem_valuationOrders h2 hc.symm h1 h2').pow_left).mul_left
      (isCoprime_cyclotomic_of_mem_valuationOrders h2 hc.symm h3 h2')
  · rw [proj_fromPoly, ← proj_mk_restrict (valuationOrders_subset 0)
      (mul_mem (cyclotomic_pow_mem_cycloIndex h1 3) (cyclotomic_mem_cycloIndex h3)),
      restrict_valuationOrdersEquiv_symm, Pi.single_eq_same, map_one,
      eq_comm, ← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk]
    exact ⟨C ⅟2 ^ 3, by
      dsimp only; rw [cyclotomic_one, cyclotomic_three]
      linear_combination (4 * C (⅟2 : R) ^ 2 + 2 * C ⅟2 + 1) * h2C⟩
  · rw [proj_fromPoly, ← proj_mk_restrict (valuationOrders_subset _)
      (cyclotomic_mem_cycloIndex h2'), restrict_valuationOrdersEquiv_symm, Pi.single_eq_of_ne hc,
      map_zero, eq_comm, AdjoinRoot.mk_eq_zero]
    exact ⟨C ⅟2 ^ 3 * (X ^ 4 - 3 * X ^ 3 + 4 * X ^ 2 - 5 * X + 7), by
      dsimp only; rw [cyclotomic_two]; ring⟩

/-- The representative of `e_0` modulo `P_3` reduces to its representative modulo `P_2`. -/
example :
    factorialPoly R 2 ∣ C (⅟2 : R) ^ 3 * (7 + 2 * X - X ^ 2 + X ^ 3 - 2 * X ^ 4 + X ^ 5) -
      C ⅟2 ^ 2 * (3 + 2 * X - X ^ 2) := by
  have h2C : (2 : R[X]) * C ⅟2 = 1 := by rw [← C_ofNat, ← C_mul, mul_invOf_self, C_1]
  refine ⟨C ⅟2 ^ 3 * (X ^ 2 - X + 1), ?_⟩
  simp only [factorialPoly_def, Finset.prod_range_succ, Finset.prod_range_zero]
  linear_combination (-C (⅟2 : R) ^ 2 * (X - 3) * (X + 1)) * h2C

/-- Both representatives of `e_0` are idempotent, modulo `P_2` and `P_3`. The first is one modulo
`Φ₁²` and the second one modulo `Φ₁³ Φ₃`, the parts of `P_2` and `P_3` at the odd orders, and both
are zero modulo `Φ₂`. -/
example :
    factorialPoly R 2 ∣ (C (⅟2 : R) ^ 2 * (3 + 2 * X - X ^ 2)) ^ 2 -
        C ⅟2 ^ 2 * (3 + 2 * X - X ^ 2) ∧
      factorialPoly R 3 ∣
        (C (⅟2 : R) ^ 3 * (7 + 2 * X - X ^ 2 + X ^ 3 - 2 * X ^ 4 + X ^ 5)) ^ 2 -
          C ⅟2 ^ 3 * (7 + 2 * X - X ^ 2 + X ^ 3 - 2 * X ^ 4 + X ^ 5) ∧
      cyclotomic 1 R ^ 2 ∣ C (⅟2 : R) ^ 2 * (3 + 2 * X - X ^ 2) - 1 ∧
      cyclotomic 2 R ∣ C (⅟2 : R) ^ 2 * (3 + 2 * X - X ^ 2) ∧
      cyclotomic 1 R ^ 3 * cyclotomic 3 R ∣
        C (⅟2 : R) ^ 3 * (7 + 2 * X - X ^ 2 + X ^ 3 - 2 * X ^ 4 + X ^ 5) - 1 ∧
      cyclotomic 2 R ∣ C (⅟2 : R) ^ 3 * (7 + 2 * X - X ^ 2 + X ^ 3 - 2 * X ^ 4 + X ^ 5) := by
  have h2C : (2 : R[X]) * C ⅟2 = 1 := by rw [← C_ofNat, ← C_mul, mul_invOf_self, C_1]
  simp only [factorialPoly_def, Finset.prod_range_succ, Finset.prod_range_zero, cyclotomic_one,
    cyclotomic_two, cyclotomic_three]
  refine ⟨⟨C ⅟2 ^ 4 * (X - 3), ?_⟩, ⟨C ⅟2 ^ 6 * (-X ^ 4 + 3 * X ^ 3 - 4 * X ^ 2 + 5 * X - 7), ?_⟩,
    ⟨-C ⅟2 ^ 2, ?_⟩, ⟨C ⅟2 ^ 2 * (3 - X), by ring⟩, ⟨C ⅟2 ^ 3, ?_⟩,
    ⟨C ⅟2 ^ 3 * (X ^ 4 - 3 * X ^ 3 + 4 * X ^ 2 - 5 * X + 7), by ring⟩⟩
  · linear_combination (-C (⅟2 : R) ^ 2 * (X - 3) * (X + 1) * (2 * C ⅟2 + 1)) * h2C
  · linear_combination (C (⅟2 : R) ^ 3 * (X + 1) * (4 * C ⅟2 ^ 2 + 2 * C ⅟2 + 1) *
      (X ^ 4 - 3 * X ^ 3 + 4 * X ^ 2 - 5 * X + 7)) * h2C
  · linear_combination (2 * C (⅟2 : R) + 1) * h2C
  · linear_combination (4 * C (⅟2 : R) ^ 2 + 2 * C ⅟2 + 1) * h2C

/-- The complementary projector `1 - e_0` has value one at `-1`, but the Taylor expansion at `1`
and the restriction to the order one both kill it. So neither map is injective after inverting
`2`, while over `ℤ` both are (`TauCeti.CycloCompletion.taylorAt_pos_injective`,
`TauCeti.CycloCompletion.restrict_int_injective`): inverting `2` disconnects the orders. -/
example [Nontrivial R] :
    let e₀ : CycloCompletion R {n | 0 < n} := (valuationOrdersEquiv (R := R) (Δ := 2)
      (by simpa using isUnit_of_invertible (2 : R))).symm (Pi.single 0 1)
    evalRoot (S := {n | 0 < n}) (n := 2) (by simp) (-1 : R) (by simp) (1 - e₀) = 1 ∧
      taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : R) (by simp) (1 - e₀) = 0 ∧
      restrict R (by simp : ({1} : Set ℕ) ⊆ {n | 0 < n}) (1 - e₀) = 0 ∧
      ¬Function.Injective (taylorAt (R := R) (S := {n | 0 < n}) (n := 1) (by simp) (1 : R)
        (by simp)) ∧
      ¬Function.Injective (restrict R (by simp : ({1} : Set ℕ) ⊆ {n | 0 < n})) := by
  intro e₀
  have hc : (fun p : (2 : ℕ).primeFactors ↦ (2 : ℕ).factorization p) ≠ 0 := fun h ↦ by
    simpa [Nat.prime_two.factorization_self] using congrFun h ⟨2, by simp [Nat.prime_two]⟩
  have h1 : (1 : ℕ) ∈ valuationOrders 2 0 := by simp
  have hv : evalRoot (S := {n | 0 < n}) (n := 2) (by simp) (-1 : R) (by simp) (1 - e₀) = 1 := by
    rw [map_sub, map_one, ← evalRoot_restrict (valuationOrders_subset _)
      (mem_valuationOrders_factorization (Δ := 2) two_pos), restrict_valuationOrdersEquiv_symm,
      Pi.single_eq_of_ne hc, map_zero, sub_zero]
  have ht : taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : R) (by simp) (1 - e₀) = 0 := by
    rw [map_sub, map_one, ← taylorAt_restrict (valuationOrders_subset 0) h1,
      restrict_valuationOrdersEquiv_symm, Pi.single_eq_same, map_one, sub_self]
  have hr : restrict R (by simp : ({1} : Set ℕ) ⊆ {n | 0 < n}) (1 - e₀) = 0 := by
    rw [← restrict_restrict (Set.singleton_subset_iff.2 h1) (valuationOrders_subset 0), map_sub,
      map_one, restrict_valuationOrdersEquiv_symm, Pi.single_eq_same, sub_self, map_zero]
  have hne : 1 - e₀ ≠ 0 := fun h ↦ zero_ne_one (α := R) (by rw [← hv, h, map_zero])
  exact ⟨hv, ht, hr, fun h ↦ hne (h (ht.trans (map_zero _).symm)),
    fun h ↦ hne (h (hr.trans (map_zero _).symm))⟩

/-- Over `𝔽_2`, where `3` is a unit, the projector onto the orders prime to `3` is `q⁵ + q + 1`
modulo `P_3`. -/
example :
    proj (factorialIndex (ZMod 2) 3)
        ((valuationOrdersEquiv (R := ZMod 2) (Δ := 3) (isUnit_iff_ne_zero.2 (by decide))).symm
          (Pi.single 0 1)) = AdjoinRoot.mk _ (X ^ 5 + X + 1) := by
  have h3 : IsUnit ((3 : ℕ) : ZMod 2) := isUnit_iff_ne_zero.2 (by decide)
  have hc : (fun p : (3 : ℕ).primeFactors ↦ (3 : ℕ).factorization p) ≠ 0 := fun h ↦ by
    simpa [Nat.prime_three.factorization_self] using congrFun h ⟨3, by simp [Nat.prime_three]⟩
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have h1 : (1 : ℕ) ∈ valuationOrders 3 0 := by simp
  have h2m : (2 : ℕ) ∈ valuationOrders 3 0 :=
    (mem_valuationOrders_zero three_ne_zero).2 ⟨by norm_num, by decide⟩
  have h3' := mem_valuationOrders_factorization (Δ := 3) (n := 3) (by norm_num)
  refine (proj_eq_proj_of_isCoprime (f := ⟨cyclotomic 1 (ZMod 2) ^ 3 * cyclotomic 2 (ZMod 2),
    mul_mem (cyclotomic_pow_mem_cycloIndex (S := {n | 0 < n}) (by simp) 3)
    (cyclotomic_mem_cycloIndex (S := {n | 0 < n}) (by simp))⟩)
    (g := ⟨cyclotomic 3 (ZMod 2), cyclotomic_mem_cycloIndex (S := {n | 0 < n}) (by simp)⟩)
    (dvd_of_eq ?_) ?_ ?_ ?_).trans (proj_fromPoly _ _)
  · rw [coe_factorialIndex_three (R := ZMod 2)]
    ring
  · exact ((isCoprime_cyclotomic_of_mem_valuationOrders h3 hc.symm h1 h3').pow_left).mul_left
      (isCoprime_cyclotomic_of_mem_valuationOrders h3 hc.symm h2m h3')
  · rw [proj_fromPoly, ← proj_mk_restrict (valuationOrders_subset 0)
      (mul_mem (cyclotomic_pow_mem_cycloIndex h1 3) (cyclotomic_mem_cycloIndex h2m)),
      restrict_valuationOrdersEquiv_symm, Pi.single_eq_same, map_one,
      eq_comm, ← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk]
    exact ⟨X, by
      dsimp only; rw [cyclotomic_one, cyclotomic_two]
      linear_combination (X * (X ^ 3 - X + 1)) * h2⟩
  · rw [proj_fromPoly, ← proj_mk_restrict (valuationOrders_subset _)
      (cyclotomic_mem_cycloIndex h3'), restrict_valuationOrdersEquiv_symm, Pi.single_eq_of_ne hc,
      map_zero, eq_comm, AdjoinRoot.mk_eq_zero]
    exact ⟨X ^ 3 + X ^ 2 + 1, by
      dsimp only; rw [cyclotomic_three]; linear_combination (-X ^ 2 * (X ^ 2 + X + 1)) * h2⟩

/-- Over `𝔽_2`, `q⁵ + q + 1` is one modulo `(q + 1)⁴` and zero modulo `Φ₃`, and its square agrees
with it modulo `P_3`, which is `(q + 1)⁴ Φ₃` over `𝔽_2`. -/
example : (X + 1) ^ 4 ∣ (X ^ 5 + X + 1 : (ZMod 2)[X]) - 1 ∧
    cyclotomic 3 (ZMod 2) ∣ X ^ 5 + X + 1 ∧
      factorialPoly (ZMod 2) 3 ∣ (X ^ 5 + X + 1) ^ 2 - (X ^ 5 + X + 1) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  simp only [factorialPoly_def, Finset.prod_range_succ, Finset.prod_range_zero, cyclotomic_three]
  refine ⟨⟨X, ?_⟩, ⟨X ^ 3 + X ^ 2 + 1, ?_⟩, ⟨X * (X ^ 3 + X ^ 2 + 1), ?_⟩⟩
  · linear_combination (-X ^ 2 * (2 * X ^ 2 + 3 * X + 2)) * h2
  · linear_combination (-X ^ 2 * (X ^ 2 + X + 1)) * h2
  · linear_combination
      (X ^ 2 * (X ^ 2 + X + 1) * (X ^ 6 - X ^ 5 - X ^ 4 + 2 * X ^ 3 - X + 1)) * h2

end Projectors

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
