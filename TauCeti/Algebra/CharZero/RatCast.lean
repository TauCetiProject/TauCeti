/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.NormNum.Basic

/-!
# Rational combinations of `1` and an irrational element

Let `K` be a division ring of characteristic zero and let `β ∈ K` be irrational, that is, not the
image of a rational number. Then the rational combinations `a + b β` are pairwise distinct
(`TauCeti.ratCast_add_ratCast_mul_injective`): the map `(a, b) ↦ a + b β` from `ℚ × ℚ` to `K` is
injective. For example, the integer grid points `u + v β` used in transcendence proofs are
distinct.

In characteristic zero, a rational number belongs to the integer subring exactly when its
reduced denominator is one (`TauCeti.ratCast_mem_intCast_range_iff`). This also determines
when the inverse of a natural number cast lies in that subring.

The file also records three elementary facts about irrational and nonintegral elements of a
division ring `K`, which need no characteristic assumption:

* `TauCeti.notMem_range_intCast_of_notMem_range_ratCast`: an irrational element is not an integer.
* `TauCeti.notMem_range_ratCast_of_map_ne`: ring homomorphisms out of `K` agree on rational
  elements, so an element on which two of them differ is irrational.
* `RingHom.map_ne_intCast`: a ring homomorphism from `K` to a nontrivial ring sends a nonintegral
  element to a nonintegral value.
-/

public section

namespace TauCeti

/-- **Rational combinations of `1` and an irrational element are distinct**: if `β` in a division
ring of characteristic zero is not the image of a rational number, then `(a, b) ↦ a + b β` is
injective on `ℚ × ℚ`. -/
theorem ratCast_add_ratCast_mul_injective {K : Type*} [DivisionRing K] [CharZero K] {β : K}
    (hβ : ∀ q : ℚ, (q : K) ≠ β) :
    Function.Injective fun p : ℚ × ℚ ↦ (p.1 : K) + p.2 * β := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only at h
  obtain rfl | hb := eq_or_ne b b'
  · simpa using h
  refine absurd ?_ (hβ ((b' - b)⁻¹ * (a - a')))
  have hb' : ((b' - b : ℚ) : K) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hb.symm
  rw [Rat.cast_mul, Rat.cast_inv, inv_mul_eq_iff_eq_mul₀ hb']
  push_cast
  rw [sub_mul, sub_eq_sub_iff_add_eq_add, add_comm (_ * β), h, add_comm]

/-- A rational number maps into the integer subring of a characteristic-zero division ring
exactly when its reduced denominator is one. -/
@[simp↓]
theorem ratCast_mem_intCast_range_iff {K : Type*} [DivisionRing K] [CharZero K] (q : ℚ) :
    (q : K) ∈ (Int.castRingHom K).range ↔ q.den = 1 := by
  simp only [RingHom.mem_range, eq_intCast]
  rw [← Subring.mem_bot, ← Rat.coe_castHom, ← Subring.mem_comap,
    ← Subring.map_bot (Rat.castHom K),
    Subring.comap_map_eq_self_of_injective (Rat.cast_injective (α := K)), Subring.mem_bot]
  constructor
  · rintro ⟨n, rfl⟩
    exact Rat.den_intCast n
  · exact fun h ↦ ⟨q.num, (Rat.den_eq_one_iff q).mp h⟩

/-- In a characteristic-zero division ring, the inverse of a natural-number cast belongs
to the integer subring exactly for zero and one. Lean uses the convention `0⁻¹ = 0`. -/
@[simp high]
theorem inv_natCast_mem_intCast_range_iff {K : Type*} [DivisionRing K] [CharZero K] (n : ℕ) :
    (n : K)⁻¹ ∈ (Int.castRingHom K).range ↔ n ≤ 1 := by
  have h := ratCast_mem_intCast_range_iff (K := K) (n : ℚ)⁻¹
  rw [Rat.cast_inv, Rat.cast_natCast, Rat.inv_natCast_den] at h
  exact h.trans (by split <;> omega)

/-- An irrational element of a division ring is not an integer. -/
theorem notMem_range_intCast_of_notMem_range_ratCast {K : Type*} [DivisionRing K] {x : K}
    (hx : x ∉ Set.range ((↑) : ℚ → K)) : x ∉ Set.range ((↑) : ℤ → K) :=
  fun ⟨n, hn⟩ ↦ hx ⟨n, by simp [hn]⟩

/-- Ring homomorphisms out of a division ring agree on rational elements, so an element on which
two of them differ is irrational. -/
theorem notMem_range_ratCast_of_map_ne {K L : Type*} [DivisionRing K] [DivisionRing L]
    {f g : K →+* L} {x : K} (h : f x ≠ g x) : x ∉ Set.range ((↑) : ℚ → K) := by
  rintro ⟨q, rfl⟩
  simp at h

end TauCeti

/-- A ring homomorphism from a division ring to a nontrivial ring takes no integer value at a
nonintegral element. -/
theorem RingHom.map_ne_intCast {K L : Type*} [DivisionRing K] [Ring L] [Nontrivial L]
    (v : K →+* L) {x : K} (hx : x ∉ Set.range ((↑) : ℤ → K)) (n : ℤ) : v x ≠ n := by
  intro h
  have : v (x - n) = 0 := by simp [h]
  rw [map_eq_zero, sub_eq_zero] at this
  exact hx ⟨n, this.symm⟩
