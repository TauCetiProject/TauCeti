/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Operations

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.GroupTheory.OrderOfElement

/-!
# Injectivity of powers on a powered finite family

A single positive exponent captures all coincidences of equal positive powers in a finite family.
The argument works in any monoid. On the resulting range every positive power map is injective.
-/

public section

namespace TauCeti

open Finset

/-- No cancellation or commutativity is needed. For each pair that collides under some
positive power, take one such exponent. A common multiple captures all collisions at once. -/
theorem exists_pos_pow_eq_pow_iff {G ι : Type*} [Monoid G] [Finite ι]
    (α : ι → G) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j, α i ^ d = α j ^ d ↔ ∃ m : ℕ, 0 < m ∧ α i ^ m = α j ^ m := by
  classical
  let _ := Fintype.ofFinite ι
  have hex (p : ι × ι) : ∃ k : ℕ, 0 < k ∧
      ((∃ m : ℕ, 0 < m ∧ α p.1 ^ m = α p.2 ^ m) → α p.1 ^ k = α p.2 ^ k) := by
    by_cases h : ∃ m : ℕ, 0 < m ∧ α p.1 ^ m = α p.2 ^ m
    · obtain ⟨m, hm, he⟩ := h
      exact ⟨m, hm, fun _ ↦ he⟩
    · exact ⟨1, Nat.one_pos, fun he ↦ (h he).elim⟩
  choose k hk he using hex
  let d := univ.lcm k
  have hd : 0 < d := Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun p _ ↦ (hk p).ne'
  refine ⟨d, hd, fun i j ↦ ⟨fun h ↦ ⟨d, hd, h⟩, fun h ↦ ?_⟩⟩
  have hij : α i ^ k (i, j) = α j ^ k (i, j) := he (i, j) h
  obtain ⟨l, hl⟩ : k (i, j) ∣ d := Finset.dvd_lcm (mem_univ _)
  rw [hl, pow_mul, pow_mul, hij]

/-- For a finite family in a commutative group, some positive power of the family has a range
on which every positive power map is injective. -/
theorem exists_pos_injOn_pow_range_pow {G ι : Type*} [CommGroup G] [Finite ι] (α : ι → G) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → Set.InjOn (fun x : G ↦ x ^ n) (Set.range (α · ^ d)) := by
  obtain ⟨d, hd, h⟩ := exists_pos_pow_eq_pow_iff α
  refine ⟨d, hd, ?_⟩
  rintro n hn _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ heq
  exact (h i j).mpr ⟨d * n, mul_pos hd hn, by simpa only [pow_mul] using heq⟩

end TauCeti
