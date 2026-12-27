/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.UniversalValues.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.UniversalValues.Injective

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

Over `ℤ[1/Δ]` with `Δ > 1` the positive orders are not connected, as the primes dividing `Δ` are
units. But `ℤ[1/Δ]` is separated at every prime not dividing `Δ`, so the universal values at all
positive orders still determine the elements of `ℤ[1/Δ][q]^{n > 0}`. The same holds over every
domain separated at some prime: over `ℤ[X]`, which is not algebraic over `ℤ`, and over `ZMod 2`,
whose positive orders are not connected either. Over `ℚ`, separated at no prime, the universal
values do not determine the elements: `Φ_1` is coprime to every other `Φ_m`.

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
    · exact (cycloAdjacent_iff_of_charP (R := ZMod 2) Nat.prime_two
        (Nat.one_lt_two_pow a.succ_ne_zero).ne).2 ⟨a + 1, a.succ_pos, .inr (one_mul _).symm⟩
  refine universalValues_injective (n := 1) ?_ _ ⟨0, pow_zero 2⟩
    ((Set.infinite_range_of_injective (Nat.pow_right_injective le_rfl)).mono ?_)
  · refine Relation.isChainConnectedOn_iff_exists.2 ⟨1, ⟨0, pow_zero 2⟩, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact .single ⟨⟨0, pow_zero 2⟩, ⟨a, rfl⟩, hadj a⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, hadj a⟩

/-- Over `ℤ[X]`, which is separated at `2` but not algebraic over `ℤ`, an element of
`ℤ[X][q]^{n > 0}` is determined by its universal values at all positive orders. -/
example : Function.Injective (universalValues ℤ[X] (S := {n | 0 < n}) subset_rfl) :=
  universalValues_pos_injective Nat.prime_two <| isHausdorff_span_singleton_iff_not_isUnit.2 <| by
    rw [Nat.cast_ofNat, ← C_ofNat, isUnit_C, Int.isUnit_iff]
    decide

/-- Over `ZMod 2` the positive orders are not connected, as `3` is a unit, but the universal values
at all positive orders determine the elements of `(ZMod 2)[q]^{n > 0}`. -/
example : ¬IsCycloAdjConnected (ZMod 2) {n | 0 < n} ∧
    Function.Injective (universalValues (ZMod 2) (S := {n | 0 < n}) subset_rfl) :=
  ⟨fun h ↦ (isCycloAdjConnected_pos_iff (R := ZMod 2).1 h 3
    Nat.prime_three).not_isUnit_of_span_singleton
    (isUnit_iff_ne_zero.2 (by decide)), universalValues_pos_injective Nat.prime_two
      (isHausdorff_span_singleton_iff_not_isUnit.2 (by rw [isUnit_iff_ne_zero]; decide))⟩

/-- Over `ℤ[1/2]` the positive orders are not connected, as `2` is a unit, but the universal values
at all positive orders still determine the elements of `ℤ[1/2][q]^{n > 0}`. -/
example : ¬IsCycloAdjConnected (Localization.Away (2 : ℤ)) {n | 0 < n} ∧
    Function.Injective
      (universalValues (Localization.Away (2 : ℤ)) (S := {n | 0 < n}) subset_rfl) := by
  have : IsDomain (Localization.Away (2 : ℤ)) := Localization.Away.isDomain (by norm_num)
  refine ⟨fun h ↦ (isCycloAdjConnected_pos_iff (R := Localization.Away (2 : ℤ)).1 h 2
    Nat.prime_two).not_isUnit_of_span_singleton ?_, by
      exact_mod_cast universalValues_pos_injective_of_isLocalizationAway 2⟩
  simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : ℤ)) (2 : ℤ)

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
