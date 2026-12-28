/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Basic
import TauCeti.NumberTheory.Cyclotomic.WInvariant.DyadicPrimary
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Finite
import TauCeti.NumberTheory.Cyclotomic.WInvariant.OddPrimary
import TauCeti.NumberTheory.Padics.PadicVal.Int

/-!
# The numbers `w_i(ℚ)`

This file computes the order `w_i(ℚ)` of the group `W_i(ℚ) = H⁰(ℚ, ℚ/ℤ(i))` for `i ≠ 0`. It is `2`
for odd `i`, and for even `i` it is

`w_i(ℚ) = 2 ^ (2 + v₂(i)) * ∏ ℓ ^ (1 + v_ℓ(i))`,

where the product runs over the odd primes `ℓ` such that `ℓ - 1` divides `i`. For example
`w_2(ℚ) = 24`, `w_4(ℚ) = 240` and `w_6(ℚ) = 504`. The group `W_0(ℚ)` is infinite. The roots of
unity are taken in any normal extension `K` of `ℚ` that contains all of them, for instance an
algebraic closure or the maximal abelian extension of `ℚ`.

The group `W_i(ℚ)` is the target of the `e`-invariant on the torsion of `K_{2i-1}(ℤ)`. For even
`i > 0`, the number `w_i(ℚ)` is the denominator of `B_i / 2i`.

## Main results

* `TauCeti.wInvariant_rat_of_odd`: `w_i(ℚ) = 2` for odd `i`.
* `TauCeti.wInvariant_rat_of_even`: the product formula for `w_i(ℚ)` for even `i ≠ 0`.
* `TauCeti.wInvariant_rat_two`: `w_2(ℚ) = 24`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Example 2.1.2 and Lemma 2.4.
-/

public section

namespace TauCeti

variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [∀ n : ℕ+, HasEnoughRootsOfUnity K n]
  {i : ℤ}

/-- For a prime `ℓ` such that `ℓ - 1` does not divide `i`, the `ℓ`-primary part of `W_i(ℚ)` is
trivial. The condition implies that `ℓ` is odd and `i ≠ 0`. -/
private theorem primary_rat_eq_bot {ℓ : ℕ} (hp : ℓ.Prime) (h : ¬ ((ℓ - 1 : ℕ) : ℤ) ∣ i) :
    WInvariant.primary ℚ K i ℓ = ⊥ := by
  have h2 : ℓ ≠ 2 := by rintro rfl; simp at h
  have hi : i ≠ 0 := by rintro rfl; simp at h
  have : Fact ℓ.Prime := ⟨hp⟩
  have (n : ℕ) : HasEnoughRootsOfUnity K (ℓ ^ n) :=
    ‹∀ n : ℕ+, HasEnoughRootsOfUnity K n› ⟨ℓ ^ n, pow_pos hp.pos n⟩
  have hcard := WInvariant.natCard_primary_rat K h2 hi
  rw [ite_eq_right h] at hcard
  exact Submodule.subsingleton_iff_eq_bot.1 (Nat.card_eq_one_iff_unique.1 hcard).1

/-- **`w_i(ℚ) = 2` for odd `i`.** -/
theorem wInvariant_rat_of_odd (hi : Odd i) : wInvariant ℚ K i = 2 := by
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have := WInvariant.finite_of_numberField ℚ K hi0
  have (n : ℕ) : HasEnoughRootsOfUnity K (2 ^ n) :=
    ‹∀ n : ℕ+, HasEnoughRootsOfUnity K n› ⟨2 ^ n, Nat.two_pow_pos n⟩
  rw [wInvariant_eq_prod_primary_of_forall_notMem (S := {2}) (by simp [Nat.prime_two]),
    Finset.prod_singleton, WInvariant.natCard_primary_two_rat K hi0, ite_eq_left hi]
  intro ℓ hp h2
  rw [Finset.mem_singleton] at h2
  refine primary_rat_eq_bot K hp fun h ↦ Int.not_even_iff_odd.2 hi ?_
  exact ((Int.even_natCast _).2 (hp.even_sub_one h2)).trans_dvd h

/-- **The numbers `w_i(ℚ)` for even `i ≠ 0`.** The number `w_i(ℚ)` is the product of
`2 ^ (2 + v₂(i))` and of the powers `ℓ ^ (1 + v_ℓ(i))` for the odd primes `ℓ` such that `ℓ - 1`
divides `i`. These primes satisfy `ℓ ≤ |i| + 1`. -/
theorem wInvariant_rat_of_even (hi : i ≠ 0) (h2 : Even i) :
    wInvariant ℚ K i = 2 ^ (2 + padicValInt 2 i) *
      ∏ ℓ ∈ Finset.range (i.natAbs + 2) with ℓ.Prime ∧ ℓ ≠ 2 ∧ ((ℓ - 1 : ℕ) : ℤ) ∣ i,
        ℓ ^ (1 + padicValInt ℓ i) := by
  have := WInvariant.finite_of_numberField ℚ K hi
  have (ℓ : ℕ) [NeZero ℓ] (n : ℕ) : HasEnoughRootsOfUnity K (ℓ ^ n) :=
    ‹∀ n : ℕ+, HasEnoughRootsOfUnity K n› ⟨ℓ ^ n, NeZero.pos _⟩
  rw [wInvariant_eq_prod_primary_of_forall_notMem (S := insert 2 (Finset.filter
    (fun ℓ : ℕ ↦ ℓ.Prime ∧ ℓ ≠ 2 ∧ ((ℓ - 1 : ℕ) : ℤ) ∣ i) (Finset.range (i.natAbs + 2)))),
    Finset.prod_insert (by simp), WInvariant.natCard_primary_two_rat K hi,
    ite_eq_right (Int.not_odd_iff_even.2 h2)]
  · congr 1
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    obtain ⟨-, hp, hℓ2, hdvd⟩ := Finset.mem_filter.1 hℓ
    have : Fact ℓ.Prime := ⟨hp⟩
    rw [WInvariant.natCard_primary_rat K hℓ2 hi, ite_eq_left hdvd]
  · intro ℓ hℓ
    rcases Finset.mem_insert.1 hℓ with rfl | hℓ
    exacts [Nat.prime_two, (Finset.mem_filter.1 hℓ).2.1]
  · intro ℓ hp hℓ
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, not_or, not_and] at hℓ
    refine primary_rat_eq_bot K hp fun hdvd ↦ hℓ.2 ?_ hp hℓ.1 hdvd
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hi) (Int.natCast_dvd.1 hdvd)
    omega

/-- **`w_2(ℚ) = 24 = 2 ^ 3 * 3`.** -/
theorem wInvariant_rat_two : wInvariant ℚ K 2 = 24 := by
  rw [wInvariant_rat_of_even K two_ne_zero even_two, show Finset.filter _ _ = {3} by decide,
    Finset.prod_singleton,
    padicValInt_eq_of_dvd_of_not_dvd (p := 2) (v := 1) (by norm_num) (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 3) (v := 0) (by norm_num) (by norm_num)]
  norm_num

end TauCeti
