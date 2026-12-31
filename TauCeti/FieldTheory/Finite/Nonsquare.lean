/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Complementary nonsquares in a finite field

The nonzero squares of a finite field `F` form a subgroup of index at most two in `Fˣ`, so the
product of two nonsquares is a square. In characteristic two every element is a square and the
statement is vacuous; otherwise it is multiplicativity of the quadratic character. In odd
characteristic nonsquares exist, so a field in which every element is a square is then infinite.

In a finite field `F` of odd characteristic some `x` has both `x` and `1 - x` nonsquares. Indeed,
multiplication by a fixed nonsquare sends the nonzero squares injectively to the nonsquares, so
there are at least as many nonsquares as nonzero squares. If `1 - x` were a square for every
nonsquare `x`, then `x ↦ 1 - x` would send the nonsquares injectively to the nonzero squares
other than `1`, which are fewer.

This is the input to the vanishing of every Steinberg symbol over a finite field: writing `x` and
`1 - x` as powers of a generator `g` of the cyclic group `Fˣ`, both exponents are odd, so the
relation `{x, 1 - x} = 0` kills the two-torsion symbol `{g, g}`.

## Main results

* `TauCeti.infinite_of_forall_isSquare`: a field of characteristic other than `2` in
  which every element is a square is infinite.
* `TauCeti.FiniteField.isSquare_mul_of_not_isSquare`: in a finite field, the product of two
  nonsquares is a square.
* `TauCeti.FiniteField.isSquare_or_isSquare_neg`: in a finite field in which `-1` is not a square,
  every element is a square up to sign.
* `TauCeti.FiniteField.exists_not_isSquare_and_not_isSquare_one_sub`: in a finite field of
  characteristic other than `2`, some `x` has `x` and `1 - x` both nonsquares.
* `TauCeti.FiniteField.exists_odd_zpow_add_eq_one`: in a finite field of characteristic other than
  `2`, any generator `g` of `Fˣ` has odd powers summing to `1`.

## References

* C. Weibel, *The K-book*, Chapter III, Corollary 6.1.1.
-/

public section

namespace TauCeti.FiniteField

variable {F : Type*} [Field F] [Finite F]

/-- A field of characteristic different from two in which every element is a square is infinite. -/
theorem _root_.TauCeti.infinite_of_forall_isSquare {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (hsq : ∀ a : k, IsSquare a) : Infinite k :=
  not_finite_iff_infinite.mp fun _ ↦
    have ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := k) fun hc ↦
      h2 (by simpa using (ringChar.spec k 2).mpr hc.dvd)
    ha (hsq a)

/-- In a finite field the product of two nonsquares is a square. -/
theorem isSquare_mul_of_not_isSquare {a b : F} (ha : ¬IsSquare a) (hb : ¬IsSquare b) :
    IsSquare (a * b) := by
  classical
  have := Fintype.ofFinite F
  by_cases hF : ringChar F = 2
  · exact FiniteField.isSquare_of_char_two hF _
  have ha0 : a ≠ 0 := by rintro rfl; exact ha IsSquare.zero
  have hb0 : b ≠ 0 := by rintro rfl; exact hb IsSquare.zero
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr ha, quadraticChar_neg_one_iff_not_isSquare.mpr hb,
    neg_one_mul, neg_neg]

/-- If `-1` is not a square in a finite field, then every element is a square up to sign. -/
theorem isSquare_or_isSquare_neg (h : ¬IsSquare (-1 : F)) (a : F) : IsSquare a ∨ IsSquare (-a) :=
  or_iff_not_imp_left.2 fun ha ↦ by simpa using isSquare_mul_of_not_isSquare h ha

/-- **Complementary nonsquares.** In a finite field of characteristic other than `2` there is an
`x` such that neither `x` nor `1 - x` is a square. -/
theorem exists_not_isSquare_and_not_isSquare_one_sub (hF : ringChar F ≠ 2) :
    ∃ x : F, ¬IsSquare x ∧ ¬IsSquare (1 - x) := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare hF
  have hn0 : n ≠ 0 := by rintro rfl; exact hn IsSquare.zero
  by_contra! h
  let N := Finset.univ.filter fun x : F ↦ ¬IsSquare x
  let Q := Finset.univ.filter fun x : F ↦ IsSquare x ∧ x ≠ 0
  -- A nonzero square times the nonsquare `n` is a nonsquare.
  have hQN : Q.card ≤ N.card := by
    refine Finset.card_le_card_of_injOn (n * ·) (fun a ha ↦ ?_)
      (mul_right_injective₀ hn0).injOn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, N, Q] at ha ⊢
    obtain ⟨⟨c, rfl⟩, hc⟩ := ha
    rintro ⟨b, hb⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    exact hn ⟨b * c⁻¹, by field_simp; linear_combination hb⟩
  -- Under `h`, the map `x ↦ 1 - x` sends the nonsquares into the nonzero squares other than `1`.
  have hNQ : N.card ≤ (Q.erase 1).card := by
    refine Finset.card_le_card_of_injOn (1 - ·) (fun x hx ↦ ?_) (sub_right_injective).injOn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, N] at hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx IsSquare.zero
    have hx1 : x ≠ 1 := by rintro rfl; exact hx IsSquare.one
    simp only [Finset.coe_erase, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_sdiff,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Q]
    exact ⟨⟨h x hx, sub_ne_zero.2 hx1.symm⟩, fun h1 ↦ hx0 (by linear_combination -h1)⟩
  have h1 : (1 : F) ∈ Q := by simp [Q]
  have := Finset.card_erase_of_mem h1
  have := Finset.card_pos.2 ⟨1, h1⟩
  omega

/-- In a finite field of characteristic other than `2`, any generator `g` of `Fˣ` has odd powers
`g ^ m` and `g ^ n` with `g ^ m + g ^ n = 1`. -/
theorem exists_odd_zpow_add_eq_one (hchar : ringChar F ≠ 2)
    {g : Fˣ} (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    ∃ m n : ℤ, Odd m ∧ Odd n ∧ ((g ^ m : Fˣ) : F) + (g ^ n : Fˣ) = 1 := by
  obtain ⟨x, hx, hx1⟩ := exists_not_isSquare_and_not_isSquare_one_sub hchar
  have hx0 : x ≠ 0 := by rintro rfl; exact hx IsSquare.zero
  have hx10 : 1 - x ≠ 0 := by rintro h; rw [h] at hx1; exact hx1 IsSquare.zero
  obtain ⟨m, hm⟩ := hg (Units.mk0 x hx0)
  obtain ⟨n, hn⟩ := hg (Units.mk0 (1 - x) hx10)
  have hm' : ((g ^ m : Fˣ) : F) = x := congrArg Units.val hm
  have hn' : ((g ^ n : Fˣ) : F) = 1 - x := congrArg Units.val hn
  exact ⟨m, n,
    Int.not_even_iff_odd.mp fun he ↦ hx (hm' ▸ (he.isSquare_zpow g).map (Units.coeHom F)),
    Int.not_even_iff_odd.mp fun he ↦ hx1 (hn' ▸ (he.isSquare_zpow g).map (Units.coeHom F)),
    by rw [hm', hn', add_sub_cancel]⟩

end TauCeti.FiniteField
