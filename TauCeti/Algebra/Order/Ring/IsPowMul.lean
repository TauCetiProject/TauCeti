/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Hom.GroupNorm
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.GCongr
import TauCeti.Algebra.Order.Archimedean.Basic

/-!
# Power-multiplicative functions

Mathlib's `IsPowMul f` says that `f (a ^ n) = f a ^ n` for `n ≥ 1`. Every multiplicative map, such
as the norm of a normed division ring (`normHom`) or an absolute value, is power-multiplicative
(`MulHomClass.isPowMul`).

A power-multiplicative function `f` on a monoid with a distributive negation, such as a ring, that
is also nonnegative and submultiplicative, with values in a linearly ordered monoid with zero in
which multiplication on the right by a positive element is strictly monotone, is invariant under
negation: `f (-a) = f a` (`IsPowMul.map_neg_eq_map`). Neither negation invariance nor `f 1 ≤ 1` is
assumed. This lets the root bound
`Polynomial.Monic.exists_apply_pow_le_apply_coeff_of_eval_eq_zero` use the leading-term criterion
`IsNonarchimedean.apply_eval_eq_leadingCoeff_mul_pow`, which assumes invariance under negation,
without taking that invariance as a hypothesis.

Any power-multiplicative function sending `0` to `0` into a monoid with zero and no zero divisors
vanishes on nilpotent elements (`IsPowMul.eq_zero_of_isNilpotent`).

A power-multiplicative function is at most `1` at every solution of `a ^ n = a` with `1 < n`
(`IsPowMul.apply_le_one_of_pow_eq_self`), for instance on the image of a finite field. Its value at
any element is at most the maximum of `1` and its value at a positive power of the element
(`IsPowMul.apply_le_max_one_apply_pow`).

The value of a power-multiplicative nonarchimedean additive group seminorm at `a ^ n - a`, for
`1 < n`, is the larger of its values at `a ^ n` and `a`, unless its value at `a` is `1`
(`IsPowMul.apply_pow_sub_self`). A subadditive power-multiplicative function on a commutative
semiring of prime characteristic is nonarchimedean (`IsPowMul.isNonarchimedean_of_charP`).
-/

public section

/-- A multiplicative map between monoids is power-multiplicative. Unlike `map_pow`, this needs no
`f 1 = 1`, as `IsPowMul` only concerns positive powers. -/
theorem MulHomClass.isPowMul {F R S : Type*} [Monoid R] [Monoid S] [FunLike F R S]
    [MulHomClass F R S] (f : F) : IsPowMul f := by
  intro a n hn
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, pow_one]
  | succ n _ ih => rw [pow_succ, map_mul, ih, pow_succ]

/-- A power-multiplicative function is at most `1` at an element `a` with `a ^ n = a` for some
`1 < n`. -/
theorem IsPowMul.apply_le_one_of_pow_eq_self {R Γ : Type*} [Monoid R] [MonoidWithZero Γ]
    [LinearOrder Γ] [ZeroLEOneClass Γ] [PosMulStrictMono Γ] {f : R → Γ} (hf : IsPowMul f) {a : R}
    {n : ℕ} (hn : 1 < n) (ha : a ^ n = a) : f a ≤ 1 := by
  by_contra! h
  exact (lt_self_pow₀ h hn).ne (by rw [← hf a hn.le, ha])

/-- A power-multiplicative function satisfies `f a ≤ max 1 (f (a ^ n))` for `n ≠ 0`. -/
theorem IsPowMul.apply_le_max_one_apply_pow {R Γ : Type*} [Monoid R] [MonoidWithZero Γ]
    [LinearOrder Γ] [ZeroLEOneClass Γ] [PosMulMono Γ] {f : R → Γ} (hf : IsPowMul f) {n : ℕ}
    (hn : n ≠ 0) (a : R) : f a ≤ max 1 (f (a ^ n)) := by
  rcases le_total (f a) 1 with h | h
  · exact le_max_of_le_left h
  · rw [hf a (Nat.one_le_iff_ne_zero.2 hn)]
    exact le_max_of_le_right (le_self_pow₀ h hn)

variable {R Γ : Type*} [Monoid R] [HasDistribNeg R] [MonoidWithZero Γ] [LinearOrder Γ]
  [MulPosStrictMono Γ] {f : R → Γ}

/-- A nonnegative, submultiplicative, power-multiplicative function `f`, on a monoid with a
distributive negation, with values in a linearly ordered monoid with zero in which multiplication
on the right by a positive element is strictly monotone, satisfies `f (-a) = f a`. -/
theorem IsPowMul.map_neg_eq_map (hf_pm : IsPowMul f) (hf_nn : ∀ a, 0 ≤ f a)
    (hf_mul : ∀ a b, f (a * b) ≤ f a * f b) (a : R) : f (-a) = f a := by
  -- Either `f` vanishes, or `f 1 ≤ 1` and `f (-1) ≤ 1`, as `f 1 = f 1 ^ 2 = f (-1) ^ 2`. In both
  -- cases `f (-b) ≤ f b` for every `b`, which applied to `a` and `-a` gives the equality.
  have hsq (b : R) : f (b ^ 2) = f b * f b := by rw [hf_pm b one_le_two, pow_two]
  suffices hle : ∀ b, f (-b) ≤ f b from (hle a).antisymm (by simpa using hle (-a))
  intro b
  rcases (hf_nn 1).eq_or_lt with h1 | h1
  · have h0 (c : R) : f c = 0 :=
      le_antisymm (by simpa [← h1] using hf_mul 1 c) (hf_nn c)
    rw [h0, h0]
  have h11 : f 1 ≤ 1 := (mul_le_iff_le_one_left h1).mp (by rw [← hsq, one_pow])
  have hm1 : f (-1) ≤ 1 := le_of_not_gt fun h ↦ by
    have hpos : 0 < f (-1) := (hf_nn _).lt_of_ne' <| right_ne_zero_of_mul <| by
      rw [← hsq, neg_one_sq]
      exact h1.ne'
    have := (lt_mul_iff_one_lt_left hpos).mpr h
    rw [← hsq, neg_one_sq] at this
    exact (this.trans_le h11).not_gt h
  calc f (-b) = f (-1 * b) := by rw [neg_one_mul]
    _ ≤ f (-1) * f b := hf_mul _ _
    _ ≤ 1 * f b := mul_le_mul_of_nonneg_right hm1 (hf_nn b)
    _ = f b := one_mul _

/-- A power-multiplicative function sending `0` to `0` vanishes on nilpotent elements. -/
theorem IsPowMul.eq_zero_of_isNilpotent {R S : Type*} [MonoidWithZero R] [MonoidWithZero S]
    [IsReduced S] {f : R → S} (hf : IsPowMul f) (h0 : f 0 = 0) {x : R}
    (hx : IsNilpotent x) : f x = 0 := by
  obtain ⟨n, hn⟩ := hx
  exact eq_zero_of_pow_eq_zero <| by
    rw [← hf x (Nat.le_add_left 1 n), pow_succ, hn, zero_mul, h0]

/-- If `f` is a power-multiplicative nonarchimedean additive group seminorm and `f a ≠ 1`, then the
value of `f` at `a ^ n - a` is the larger of `f a ^ n` and `f a`, for `n > 1`. -/
theorem IsPowMul.apply_pow_sub_self {S Γ F : Type*} [AddGroup S] [Pow S ℕ] [Semiring Γ]
    [LinearOrder Γ] [IsStrictOrderedRing Γ] [FunLike F S Γ] [AddGroupSeminormClass F S Γ] {f : F}
    (hf : IsPowMul f) (hna : IsNonarchimedean f) {n : ℕ} (hn : 1 < n) {a : S} (ha : f a ≠ 1) :
    f (a ^ n - a) = max (f a ^ n) (f a) := by
  have hn0 := Nat.ne_zero_of_lt hn
  rcases (apply_nonneg f a).eq_or_lt' with h0 | h0
  · refine le_antisymm ?_ (by simp [h0, hn0])
    simpa [hf a hn.le, h0, hn0] using map_sub_le_add f (a ^ n) a
  · have hne : f (a ^ n) ≠ f a := by
      rw [hf a hn.le]
      rcases ha.lt_or_gt with h | h
      · exact (pow_lt_self_of_lt_one₀ h0 h hn).ne
      · exact (lt_self_pow₀ h hn).ne'
    have hneg := AddGroupSeminormClass.map_neg_eq_map f
    rw [sub_eq_add_neg, hna.add_eq_max_of_ne hneg (by rwa [hneg]), hneg, hf a hn.le]

/-- **Every subadditive power-multiplicative function on a commutative semiring of prime
characteristic is nonarchimedean**, for instance every power-multiplicative ring seminorm. This
holds since the `p ^ n`-th power maps are additive. -/
theorem IsPowMul.isNonarchimedean_of_charP {R Γ F : Type*} [CommSemiring R] [Field Γ]
    [LinearOrder Γ] [IsStrictOrderedRing Γ] [Archimedean Γ] [FunLike F R Γ]
    [SubadditiveHomClass F R Γ] (p : ℕ) [Fact p.Prime] [CharP R p] {μ : F} (hμ : IsPowMul μ) :
    IsNonarchimedean μ := fun x y ↦ by
  have hp : p.Prime := Fact.out
  -- The function is nonnegative, since `0 ≤ μ 0 = μ (p • z) ≤ p • μ z`.
  have h0 : 0 ≤ μ 0 := by simpa using (sq_nonneg (μ 0)).trans_eq (hμ 0 one_le_two).symm
  have hnn (z : R) : 0 ≤ μ z := by
    have h := Finset.le_sum_nonempty_of_subadditive μ (map_add_le_add μ)
      (Finset.nonempty_range_iff.2 hp.ne_zero) fun _ ↦ z
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, CharP.cast_eq_zero,
      zero_mul, nsmul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right (h0.trans h) (Nat.cast_pos.2 hp.pos)
  set B := max (μ x) (μ y)
  have hB : 0 ≤ B := (hnn x).trans (le_max_left _ _)
  have hpn (n : ℕ) : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have hle (n : ℕ) : μ (x + y) ^ p ^ n ≤ 2 * B ^ p ^ n := by
    rw [← hμ _ (hpn n), add_pow_char_pow]
    refine (map_add_le_add μ _ _).trans ?_
    rw [hμ _ (hpn n), hμ _ (hpn n), two_mul]
    exact add_le_add (pow_le_pow_left₀ (hnn x) (le_max_left _ _) _)
      (pow_le_pow_left₀ (hnn y) (le_max_right _ _) _)
  rcases hB.eq_or_lt with hB0 | hB0
  · simpa [← hB0] using hle 0
  -- Compare the `p ^ j`-th powers to obtain the same bound for the exponents `2 ^ j`
  refine TauCeti.le_of_forall_pow_two_pow_le (m := 2) hB0 fun j ↦
    le_of_pow_le_pow_left₀ (Nat.one_le_iff_ne_zero.1 (hpn j)) (by positivity) ?_
  have hj : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
  calc (μ (x + y) ^ 2 ^ j) ^ p ^ j = (μ (x + y) ^ p ^ j) ^ 2 ^ j := pow_right_comm ..
    _ ≤ (2 * B ^ p ^ j) ^ 2 ^ j := pow_le_pow_left₀ (pow_nonneg (hnn _) _) (hle j) _
    _ = 2 ^ 2 ^ j * (B ^ 2 ^ j) ^ p ^ j := by rw [mul_pow, pow_right_comm]
    _ ≤ 2 ^ p ^ j * (B ^ 2 ^ j) ^ p ^ j := by gcongr; exact one_le_two
    _ = (2 * B ^ 2 ^ j) ^ p ^ j := (mul_pow ..).symm
