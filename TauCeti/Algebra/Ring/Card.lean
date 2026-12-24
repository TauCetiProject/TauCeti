/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# The cardinality of a ring

A ring with four elements is a field as soon as it has an element `x` such that `x` and `1 - x`
are units (`TauCeti.isField_of_natCard_eq_four`): its elements are then `0`, `1`, `x` and `1 - x`.

A nontrivial ring with a square root of `-1` and an element outside `{0, 1}` has at least four
elements (`TauCeti.four_le_enatCard_of_sq_eq_neg_one`): if `-1 = 1` then `x` lies outside
`{0, 1, -1}`, and otherwise `i` does, so the four-element bound for such an element (see below)
applies. Both hypotheses are needed: `𝔽₃` has no square root of `-1`, and `𝔽₂` has no element
outside `{0, 1}`.

A root of `t² - t + 1` in a nontrivial ring supplies such an element
(`TauCeti.ne_zero_and_ne_one_of_sq_sub_add_one`).

Conversely, a ring without zero divisors and with at least four elements has a nonzero element
whose square is not one (`TauCeti.exists_ne_zero_sq_ne_one_of_four_le_enatCard`), since only `1`
and `-1` square to one. The rings `𝔽₂` and `𝔽₃` have no such element. In the other direction, every
ring with an element outside `{0, 1, -1}` has at least four elements
(`TauCeti.four_le_enatCard_of_ne_zero_of_ne_one_of_ne_neg_one`), and every nontrivial ring with an
element outside `{0, 1}` has at least three (`TauCeti.three_le_enatCard_of_ne_zero_of_ne_one`).

A prime that does not divide `Nat.card R` of a nontrivial ring `R` is nonzero in `R`
(`TauCeti.natCast_ne_zero_of_not_dvd_natCard`). In particular, `3 ≠ 0` in a ring whose order is
two modulo three (`TauCeti.three_ne_zero_of_card_mod_three_eq_two`).
-/

public section

namespace TauCeti

/-- In a nontrivial ring, a root of `t² - t + 1` lies outside `{0, 1}`. -/
theorem ne_zero_and_ne_one_of_sq_sub_add_one {R : Type*} [Ring R] [Nontrivial R] {ζ : R}
    (hζ : ζ ^ 2 - ζ + 1 = 0) : ζ ≠ 0 ∧ ζ ≠ 1 := by
  constructor <;> rintro rfl <;> simp at hζ

/-- A ring with four elements is a field if it has an element `x` such that `x` and `1 - x` are
units: its elements are then `0`, `1`, `x` and `1 - x`. -/
theorem isField_of_natCard_eq_four {A : Type*} [Ring A] (hA : Nat.card A = 4) {x : A}
    (hx : IsUnit x) (hx1 : IsUnit (1 - x)) : IsField A := by
  classical
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  have := Fintype.ofFinite A
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (by rw [hA]; norm_num)
  have hA' : Fintype.card A = 4 := by rw [← Nat.card_eq_fintype_card, hA]
  have hx0 : x ≠ 0 := hx.ne_zero
  have hxne : x ≠ 1 := fun h ↦ hx1.ne_zero (by rw [h, sub_self])
  have hv0 : 1 - x ≠ 0 := hx1.ne_zero
  have hv1 : 1 - x ≠ 1 := fun h ↦ hx0 (by rwa [sub_eq_self] at h)
  -- If `x = 1 - x`, then `2` is a unit with inverse `x`, while `2 * 2 = 4 = 0`.
  have hne : x ≠ 1 - x := fun h ↦ by
    have h4 := Nat.cast_card_eq_zero A
    rw [hA', Nat.cast_ofNat] at h4
    have h2 : IsUnit (2 : A) :=
      ⟨⟨2, x, by rw [two_mul]; nth_rw 2 [h]; abel, by rw [mul_two]; nth_rw 2 [h]; abel⟩, rfl⟩
    have h22 : IsUnit ((2 : A) * 2) := h2.mul h2
    rw [(by norm_num : (2 : A) * 2 = 4), h4] at h22
    exact not_isUnit_zero h22
  have hS : ({0, 1, x, 1 - x} : Finset A) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hx0.symm, hv0.symm]),
      Finset.card_insert_of_notMem (by simp [hxne.symm, hv1.symm]), Finset.card_pair hne, hA']
  have hmem (y : A) : y = 0 ∨ y = 1 ∨ y = x ∨ y = 1 - x := by
    have hy : y ∈ ({0, 1, x, 1 - x} : Finset A) := hS ▸ Finset.mem_univ y
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hy
  refine ⟨⟨0, 1, zero_ne_one⟩, fun a b ↦ ?_, fun {y} hy ↦ ?_⟩
  · -- The four elements are polynomials in `x`, so they commute.
    rcases hmem a with rfl | rfl | rfl | rfl <;> rcases hmem b with rfl | rfl | rfl | rfl <;>
      simp [mul_sub, sub_mul]
  · rcases hmem y with rfl | rfl | rfl | rfl
    exacts [absurd rfl hy, ⟨1, mul_one 1⟩, hx.exists_right_inv, hx1.exists_right_inv]

/-- If `0 ≠ 1` and there is an element outside `{0, 1}`, there are at least three elements. This is
a converse of `ENat.exists_ne_ne_of_three_le` at `0` and `1`. -/
theorem three_le_enatCard_of_ne_zero_of_ne_one {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {x : R} (hx0 : x ≠ 0) (hx1 : x ≠ 1) : 3 ≤ ENat.card R := by
  classical
  have h : ({0, 1, x} : Finset R).card = 3 :=
    Finset.card_eq_three.2 ⟨0, 1, x, zero_ne_one, hx0.symm, hx1.symm, rfl⟩
  exact_mod_cast h ▸ Finset.card_le_enatCard ({0, 1, x} : Finset R)

/-- A ring with an element `x` outside `{0, 1, -1}` has at least four elements: `0, 1, x, x + 1`
are distinct. In particular this is a converse of
`TauCeti.exists_ne_zero_sq_ne_one_of_four_le_enatCard`, since a nonzero `x` with `x ^ 2 ≠ 1` is
neither `1` nor `-1`. -/
theorem four_le_enatCard_of_ne_zero_of_ne_one_of_ne_neg_one {R : Type*} [Ring R] {x : R}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxn : x ≠ -1) : 4 ≤ ENat.card R := by
  classical
  have : Nontrivial R := ⟨⟨x, 0, hx0⟩⟩
  have hx1n : x + 1 ≠ 0 := fun h => hxn (eq_neg_of_add_eq_zero_left h)
  have : ({0, 1, x, x + 1} : Finset R).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hx0.symm, hx1n.symm]),
      Finset.card_insert_of_notMem (by simp [hx1.symm, hx0]), Finset.card_pair (by simp)]
  exact_mod_cast this ▸ Finset.card_le_enatCard ({0, 1, x, x + 1} : Finset R)

/-- A nontrivial ring with a square root of `-1` and an element outside `{0, 1}` has at least four
elements. -/
theorem four_le_enatCard_of_sq_eq_neg_one {R : Type*} [Ring R] [Nontrivial R] {i x : R}
    (hi : i ^ 2 = -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : 4 ≤ ENat.card R := by
  rcases eq_or_ne (-1 : R) 1 with h | h
  · -- If `-1 = 1`, then `x ≠ -1`.
    exact four_le_enatCard_of_ne_zero_of_ne_one_of_ne_neg_one hx0 hx1 (by rwa [h])
  · -- Otherwise `i` lies outside `{0, 1, -1}`, since each of these squares to `0` or `1`.
    refine four_le_enatCard_of_ne_zero_of_ne_one_of_ne_neg_one (x := i) (fun h' => ?_)
      (fun h' => h ?_) (fun h' => h ?_)
    · simp [h'] at hi
    · simpa [h'] using hi.symm
    · simpa [h'] using hi.symm

/-- A ring without zero divisors and with at least four elements, finite or not, has a nonzero
element whose square is not one: only `1` and `-1` square to one, so any element outside
`{0, 1, -1}` works. -/
theorem exists_ne_zero_sq_ne_one_of_four_le_enatCard {R : Type*} [Ring R] [NoZeroDivisors R]
    (hR : 4 ≤ ENat.card R) : ∃ a : R, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  classical
  obtain ⟨a, ha⟩ := Finset.exists_notMem_of_card_lt_enatCard (s := ({0, 1, -1} : Finset R))
    (((Nat.cast_le.2 Finset.card_le_three).trans_lt (by decide)).trans_le hR)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨a, ha.1, sq_ne_one_iff.mpr ha.2⟩

section NatCast

/-- **A prime that does not divide `Nat.card R` of a nontrivial ring `R` is nonzero in it.** The
hypothesis makes `R` finite, because `Nat.card R = 0` for an infinite `R`. -/
theorem natCast_ne_zero_of_not_dvd_natCard {R : Type*} [NonAssocRing R] [Nontrivial R]
    {p : ℕ} (hp : p.Prime) (h : ¬p ∣ Nat.card R) : (p : R) ≠ 0 := by
  have : Finite R := Nat.finite_of_card_ne_zero fun h0 ↦ h (by rw [h0]; exact dvd_zero p)
  intro hp0
  -- The characteristic is a divisor of `p` other than one, so it is `p`. It also divides
  -- `Nat.card R`.
  have hchar : ringChar R = p :=
    ((Nat.dvd_prime hp).mp ((ringChar.spec R p).1 hp0)).resolve_left CharP.ringChar_ne_one
  let := Fintype.ofFinite R
  apply h
  rw [← hchar, Nat.card_eq_fintype_card]
  exact (ringChar.spec R _).1 (Nat.cast_card_eq_zero R)

/-- A ring whose order is two modulo three does not have characteristic three. -/
theorem three_ne_zero_of_card_mod_three_eq_two {R : Type*} [NonAssocRing R]
    (hq : Nat.card R % 3 = 2) : (3 : R) ≠ 0 := by
  have : Finite R := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact_mod_cast natCast_ne_zero_of_not_dvd_natCard Nat.prime_three (by omega)

end NatCast

end TauCeti

end
