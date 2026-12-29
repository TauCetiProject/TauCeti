/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency

import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Adjacent and connected cyclotomic orders

Over `ℤ` the orders `1` and `6` are not adjacent, but both are adjacent to `2`; so `{1, 6}` is
not connected, although a chain through `2` joins them in the set of all orders. The divisors of
twelve are connected over `ℤ` but not over `ℤ[1/3]`, where `3` is a unit. Over `ℚ` only equal
orders are adjacent, since `ℚ` is not separated at any prime; equal orders are adjacent all the
same.

Adjacency depends on the module and not on the ring acting on it. For the zero module all orders are
adjacent, for instance `1` and `6`. For the `ℤ`-module `ℤ/2` the orders `1` and `2` are adjacent,
but `1` and `3` are not, although they are for `ℤ`.
-/

public section

open Relation

namespace TauCeti.Examples

/-- Six is not `p ^ a` for a prime `p`: it is not a prime power. -/
private theorem six_ne_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : 6 ≠ p ^ a := by
  rintro h
  have : IsPrimePow 6 := h ▸ hp.isPrimePow.pow ha.ne'
  exact absurd this (by decide)

/-! ### Adjacency indices -/

example : cycloAdjIndex 5 5 = 0 := cycloAdjIndex_self 5

example : cycloAdjIndex 1 4 = 2 := by
  simpa using cycloAdjIndex_self_mul_prime_pow (n := 1) (a := 2) one_ne_zero Nat.prime_two
    two_ne_zero

example : cycloAdjIndex 3 12 = 2 := by
  simpa using cycloAdjIndex_self_mul_prime_pow (n := 3) (a := 2) three_ne_zero Nat.prime_two
    two_ne_zero

example : cycloAdjIndex 1 6 = 1 :=
  cycloAdjIndex_eq_one_iff.2 ⟨by decide, fun p a hp ha ↦
    ⟨by have := Nat.one_le_pow a p hp.pos; lia, by simpa using six_ne_prime_pow hp ha⟩⟩

/-- The orders `4` and `6` are distinct and neither is the other times a prime power. -/
private theorem cycloAdjIndex_four_six : cycloAdjIndex 4 6 = 1 :=
  cycloAdjIndex_eq_one_iff.2 ⟨by decide, fun p a hp _ ↦
    ⟨by have := Nat.one_le_pow a p hp.pos; lia, fun h ↦ by
      have : 4 ∣ 6 := ⟨_, h⟩
      exact absurd this (by decide)⟩⟩

/-! ### Adjacency over `ℤ` and `ℚ` -/

example : CycloAdjacent ℤ 1 2 := by
  simpa using (cycloAdjacent_self_mul_prime_pow_iff (R := ℤ) (n := 1) (a := 1) one_ne_zero
    Nat.prime_two one_ne_zero).2 (.of_isDomain _ (Ideal.span_singleton_ne_top (by decide)))

example : CycloAdjacent ℤ 2 6 :=
  cycloAdjacent_int_iff.2 (.inr ⟨3, Nat.prime_three, 1, one_pos, .inr rfl⟩)

example : CycloAdjacent ℤ 3 12 :=
  cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 2, two_pos, .inr rfl⟩)

/-- The orders `1` and `6` are not adjacent over `ℤ`: their ratio is not a prime power. -/
theorem not_cycloAdjacent_int_one_six : ¬CycloAdjacent ℤ 1 6 := by
  rw [cycloAdjacent_int_iff]
  rintro (h | ⟨p, hp, a, ha, h | h⟩)
  · exact absurd h (by decide)
  · have := Nat.one_le_pow a p hp.pos
    lia
  · exact six_ne_prime_pow hp ha (by simpa using h)

/-- Over any nonzero ring the orders `4` and `6` are not adjacent. -/
example {R : Type*} [CommRing R] [Nontrivial R] : ¬CycloAdjacent R 4 6 :=
  not_cycloAdjacent_of_cycloAdjIndex_eq_one cycloAdjIndex_four_six

/-- Equal orders are adjacent over `ℚ`, although `ℚ` is not separated at any prime. -/
example : CycloAdjacent ℚ 3 3 := cycloAdjacent_refl 3

example : ¬CycloAdjacent ℚ 1 2 := by
  rw [cycloAdjacent_iff_eq]
  decide

/-! ### Adjacency over other modules -/

/-- Over the zero module the orders `1` and `6` are adjacent. -/
example : CycloAdjacent PUnit 1 6 := cycloAdjacent_of_subsingleton 1 6

/-- The orders `1` and `2` are adjacent over `ℤ/2`, which is killed by `2`. -/
example : CycloAdjacent (ZMod 2) 1 2 :=
  (cycloAdjacent_iff_of_charP (R := ZMod 2) Nat.prime_two (by decide)).2 ⟨1, one_pos, .inr rfl⟩

/-- The orders `1` and `3` are adjacent over `ℤ` but not over the `ℤ`-module `ℤ/2`, on which `3`
acts invertibly. -/
example : CycloAdjacent ℤ 1 3 ∧ ¬CycloAdjacent (ZMod 2) 1 3 := by
  refine ⟨cycloAdjacent_int_iff.2 (.inr ⟨3, Nat.prime_three, 1, one_pos, .inr rfl⟩), fun h ↦ ?_⟩
  obtain ⟨a, ha, h | h⟩ := (cycloAdjacent_iff_of_charP (R := ZMod 2) Nat.prime_two (by decide)).1 h
  · have := Nat.one_le_two_pow (n := a)
    lia
  · exact absurd (h ▸ (dvd_pow_self 2 ha.ne').mul_left 1 : 2 ∣ 3) (by decide)

/-! ### Connected sets of orders -/

example : ¬IsCycloAdjConnected ℤ ∅ := Relation.not_isChainConnectedOn_empty

example : IsCycloAdjConnected ℤ {6} := Relation.isChainConnectedOn_singleton 6

example : IsCycloAdjConnected ℤ {1, 2} :=
  Relation.isChainConnectedOn_pair_iff.2 <|
    cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, one_pos, .inr rfl⟩)

/-- The set `{1, 6}` is not connected over `ℤ`. -/
example : ¬IsCycloAdjConnected ℤ {1, 6} :=
  fun h ↦ not_cycloAdjacent_int_one_six (Relation.isChainConnectedOn_pair_iff.1 h)

/-- In the set of all orders a chain through `2` joins `1` to `6` over `ℤ`. -/
example : ReflTransGen (fun a b ↦ a ∈ (Set.univ : Set ℕ) ∧ b ∈ (Set.univ : Set ℕ) ∧
    CycloAdjacent ℤ a b) 1 6 :=
  (ReflTransGen.single ⟨trivial, trivial,
    cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, one_pos, .inr rfl⟩)⟩).tail
    ⟨trivial, trivial, cycloAdjacent_int_iff.2 (.inr ⟨3, Nat.prime_three, 1, one_pos, .inr rfl⟩)⟩

/-- The divisors of twelve are connected over `ℤ`. -/
example : IsCycloAdjConnected ℤ ((12 : ℕ).divisors : Set ℕ) :=
  (isCycloAdjConnected_divisors_iff (by decide)).2 fun p hp ↦
    (Nat.prime_of_mem_primeFactors hp).isHausdorff_int_span_singleton

/-- The divisors of twelve are not connected over `ℤ[1/3]`, where `3` is a unit. -/
example : ¬IsCycloAdjConnected (Localization.Away (3 : ℤ)) ((12 : ℕ).divisors : Set ℕ) := by
  rw [isCycloAdjConnected_divisors_iff (R := Localization.Away (3 : ℤ)) (by decide)]
  intro h
  have : Nontrivial (Localization.Away (3 : ℤ)) :=
    (IsLocalization.injective (M := Submonoid.powers (3 : ℤ)) (Localization.Away (3 : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (by decide))).nontrivial
  have hH := h 3 (Nat.mem_primeFactors.2 ⟨Nat.prime_three, by decide, by decide⟩)
  have hu : IsUnit ((3 : ℕ) : Localization.Away (3 : ℤ)) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (3 : ℤ)) (3 : ℤ)
  exact hH.not_isUnit_of_span_singleton hu

end TauCeti.Examples
