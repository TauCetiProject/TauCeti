/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Localization.Int
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.UniversalValues.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.UniversalValues.Injective
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.ValuationClass

/-!
# Evaluation uniqueness: examples

Habiro's evaluation uniqueness theorem (Theorem 6.1) holds over every subring `R` of an algebraic
closure of `ℚ`, a domain algebraic over `ℤ`: if `S` is connected over `R` and some `n ∈ S` is
adjacent to infinitely many orders of `T ⊆ S`, the universal values at `T` determine the elements
of `R[q]^S`.

Over `ℤ` the positive orders are connected, and the order one is adjacent to every prime power. So
an element of the Habiro ring `ℤ[q]^{n > 0}` is determined by its residues modulo the `Φ_p` for `p`
prime, and also by its residues modulo the `Φ_{2 ^ (a + 1)}`.

Over `ZMod 2` the powers of two form a connected set of orders, and the residues modulo the
`Φ_{2 ^ a}` determine the elements of `(ZMod 2)[q]^{2 ^ a}`.

Over `ℤ[1/Δ]` the positive orders are not connected when `Δ > 1`, but every valuation class is: for
`Δ = 6`, `ℤ[1/6]` is separated at the primes `p ≥ 5`. So the universal values at all positive orders
still determine the elements of `ℤ[1/Δ][q]^{n > 0}`. Over `ℚ`, separated at no prime, the orders
prime to `6` are not connected, and the universal values do not determine the elements: `Φ_1` is
coprime to every other `Φ_m`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 6.1.
-/

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Habiro's evaluation uniqueness theorem (Theorem 6.1), over a subring of an algebraic closure
of `ℚ`. -/
example (R : Subring (AlgebraicClosure ℚ)) {S T : Set ℕ} (hS : IsCycloAdjConnected R S)
    (hTS : T ⊆ S) (hadj : ∃ n ∈ S, {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite) :
    Function.Injective (universalValues R hTS) := by
  have : Algebra.IsAlgebraic ℤ R := ⟨fun x ↦ (isAlgebraic_algHom_iff R.subtype.toIntAlgHom
    Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2
      (Algebra.IsAlgebraic.isAlgebraic _))⟩
  obtain ⟨n, hn, h⟩ := hadj
  exact universalValues_injective hS hTS hn h

/-- Over `ℤ`, an element of the Habiro ring is determined by its universal values at the
primes. -/
example : Function.Injective
    (universalValues ℤ (S := {n | 0 < n}) (T := {p | p.Prime}) fun _ hp ↦ hp.pos) := by
  refine universalValues_injective isCycloAdjConnected_int_pos _ (n := 1) Nat.one_pos
    (Nat.infinite_setOfPred_prime.mono fun p hp ↦ ⟨hp, ?_⟩)
  simpa using (cycloAdjacent_self_mul_prime_pow_iff one_ne_zero hp one_ne_zero).2
    hp.isHausdorff_int_span_singleton

/-- Over `ℤ`, an element of the Habiro ring is determined by its universal values at the orders
`2 ^ (a + 1)`. -/
example : Function.Injective (universalValues ℤ (S := {n | 0 < n})
    (T := Set.range fun a ↦ 2 ^ (a + 1)) (Set.range_subset_iff.2 fun _ ↦ Nat.two_pow_pos _)) := by
  refine universalValues_injective isCycloAdjConnected_int_pos _ (n := 1) Nat.one_pos
    ((Set.infinite_range_of_injective fun a b h ↦ Nat.succ_injective
      (Nat.pow_right_injective le_rfl h)).mono ?_)
  rintro _ ⟨a, rfl⟩
  refine ⟨⟨a, rfl⟩, ?_⟩
  simpa using (cycloAdjacent_self_mul_prime_pow_iff one_ne_zero Nat.prime_two
    a.succ_ne_zero).2 Nat.prime_two.isHausdorff_int_span_singleton

/-- Over `ZMod 2`, an element of `(ZMod 2)[q]^{2 ^ a}` is determined by its universal values. -/
example : Function.Injective
    (universalValues (ZMod 2) (Set.Subset.refl (Set.range fun a ↦ 2 ^ a))) := by
  have hadj (a : ℕ) : CycloAdjacent (ZMod 2) 1 (2 ^ a) := by
    rcases a with _ | a
    · exact cycloAdjacent_refl 1
    · exact (cycloAdjacent_iff_of_charP Nat.prime_two (Nat.one_lt_two_pow a.succ_ne_zero).ne).2
        ⟨a + 1, a.succ_pos, .inr (one_mul _).symm⟩
  refine universalValues_injective (n := 1) ?_ _ ⟨0, pow_zero 2⟩
    ((Set.infinite_range_of_injective (Nat.pow_right_injective le_rfl)).mono ?_)
  · refine Relation.isChainConnectedOn_iff_exists.2 ⟨1, ⟨0, pow_zero 2⟩, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact .single ⟨⟨0, pow_zero 2⟩, ⟨a, rfl⟩, hadj a⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, hadj a⟩

/-- Over `ℤ[1/6]` every valuation class for `Δ = 6` is connected, as `ℤ[1/6]` is separated at
every prime not dividing `6`. Over `ℚ`, where `5` is a unit, the orders prime to `6` are not
connected. -/
example (a : (6 : ℕ).primeFactors → ℕ) :
    IsCycloAdjConnected (Localization.Away (6 : ℤ)) (valuationOrders 6 a) ∧
      ¬IsCycloAdjConnected ℚ (valuationOrders 6 0) := by
  have : IsDomain (Localization.Away (6 : ℤ)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num))
  refine ⟨(isCycloAdjConnected_valuationOrders_iff (by norm_num) a).2 fun p hp hp6 ↦ ?_,
    fun h ↦ ?_⟩
  · rw [isHausdorff_span_singleton_iff_not_isUnit,
      isUnit_natCast_localizationAway_iff (by norm_num) hp]
    exact fun h ↦ hp6 (Nat.dvd_of_mem_primeFactors h)
  · exact ((isCycloAdjConnected_valuationOrders_iff (by norm_num) 0).1 h 5 Nat.prime_five
      (by norm_num)).not_isUnit_of_span_singleton (isUnit_iff_ne_zero.2 (by norm_num))

/-- Over `ℤ`, where `1` is a unit and every prime separates, an element of the Habiro ring is
determined by its universal values at all positive orders. -/
example : Function.Injective (universalValues ℤ (S := {n | 0 < n}) subset_rfl) :=
  universalValues_pos_injective (Δ := 1) (by simp) fun _ hp _ ↦ hp.isHausdorff_int_span_singleton

/-- Over `ℤ[1/Δ]`, an element of `ℤ[1/Δ][q]^{n > 0}` is determined by its universal values at all
positive orders. -/
example (Δ : ℕ) : Function.Injective
    (universalValues (Localization.Away (Δ : ℤ)) (S := {n | 0 < n}) subset_rfl) :=
  universalValues_pos_injective_of_isLocalizationAway Δ

/-- Over `ℚ` the universal values at all positive orders do not determine the elements of
`ℚ[q]^{n > 0}`: `Φ_1` is coprime to every other `Φ_m`. -/
example : ¬Function.Injective (universalValues ℚ (S := {n | 0 < n}) subset_rfl) :=
  universalValues_not_injective subset_rfl Nat.one_pos Nat.one_pos fun _ _ hm ↦
    cyclotomic.isCoprime_rat hm.symm

end TauCeti.Examples
