/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.Linarith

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

The value of a power-multiplicative nonarchimedean function with `f (-a) = f a` at `a ^ n - a`, for
`1 < n`, is the larger of its values at `a ^ n` and `a`, unless its value at `a` is `1`
(`IsPowMul.apply_pow_sub_self`).

A subadditive power-multiplicative function is nonarchimedean if the `m`-th power map of its source
is additive for some `1 < m`, for instance on a commutative ring of prime characteristic
(`IsPowMul.isNonarchimedean_of_forall_add_pow_eq`).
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

/-- Let `f` be a power-multiplicative nonarchimedean function with `f (-a) = f a`, for instance an
additive group seminorm or a valuation. If `f a ≠ 1`, then the value of `f` at `a ^ n - a` is the
larger of `f a ^ n` and `f a`, for `n > 1`. The hypothesis `0 ≤ f 0` implies that `f` is
nonnegative. -/
theorem IsPowMul.apply_pow_sub_self {S Γ : Type*} [AddGroup S] [Pow S ℕ] [MonoidWithZero Γ]
    [LinearOrder Γ] [PosMulStrictMono Γ] {f : S → Γ} (hf : IsPowMul f) (hna : IsNonarchimedean f)
    (h0 : 0 ≤ f 0) (hneg : ∀ a, f (-a) = f a) {n : ℕ} (hn : 1 < n) {a : S} (ha : f a ≠ 1) :
    f (a ^ n - a) = max (f a ^ n) (f a) := by
  have hnn (b : S) : 0 ≤ f b := h0.trans (by simpa [hneg] using hna b (-b))
  rcases (hnn a).eq_or_lt' with ha0 | ha0
  · have hn0 := Nat.ne_zero_of_lt hn
    refine le_antisymm ?_ (by simpa [ha0, hn0] using hnn _)
    simpa [sub_eq_add_neg, hneg, hf a hn.le] using hna (a ^ n) (-a)
  · -- If `1 < 0`, then no element of `Γ` is positive.
    have : ZeroLEOneClass Γ :=
      ⟨not_lt.1 fun h ↦ (mul_lt_mul_of_pos_left h ha0).not_ge (by simpa using ha0.le)⟩
    have hne : f (a ^ n) ≠ f a := by
      rw [hf a hn.le]
      rcases ha.lt_or_gt with h | h
      · exact (pow_lt_self_of_lt_one₀ ha0 h hn).ne
      · exact (lt_self_pow₀ h hn).ne'
    rw [sub_eq_add_neg, hna.add_eq_max_of_ne hneg (by rwa [hneg]), hneg, hf a hn.le]

/-- **A subadditive power-multiplicative function is nonarchimedean if the `m`-th power map of its
source is additive** for some `m > 1`, for instance on a commutative ring of prime
characteristic. -/
theorem IsPowMul.isNonarchimedean_of_forall_add_pow_eq {R Γ : Type*} [Add R] [Pow R ℕ] [Field Γ]
    [LinearOrder Γ] [IsStrictOrderedRing Γ] [Archimedean Γ] {f : R → Γ} (hf : IsPowMul f)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {m : ℕ} (hm : 1 < m)
    (h : ∀ x y : R, (x + y) ^ m = x ^ m + y ^ m) : IsNonarchimedean f := by
  -- The `m ^ n`-th power map is additive, so `f (x + y) ^ (m ^ n) ≤ 2 max (f x) (f y) ^ (m ^ n)`.
  have hle (n : ℕ) : ∀ x y, 0 ≤ f x → 0 ≤ f y →
      f (x + y) ^ m ^ n ≤ 2 * max (f x) (f y) ^ m ^ n := by
    induction n with
    | zero =>
      intro x y _ _
      simpa [two_mul] using (hadd x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
    | succ n ih =>
      intro x y hx hy
      have hxy := ih (x ^ m) (y ^ m) (hf x hm.le ▸ pow_nonneg hx m) (hf y hm.le ▸ pow_nonneg hy m)
      rwa [← h, hf _ hm.le, hf _ hm.le, hf _ hm.le, ← pow_left_monotoneOn.map_max hx hy,
        ← pow_mul, ← pow_mul, ← pow_succ'] at hxy
  intro x y
  by_contra! hlt
  -- By subadditivity, `f x` and `f y` are positive.
  have hx : 0 < f x := by linarith [hadd x y, le_max_right (f x) (f y)]
  have hy : 0 < f y := by linarith [hadd x y, le_max_left (f x) (f y)]
  have hB : 0 < max (f x) (f y) := lt_max_of_lt_left hx
  have h1 := (one_lt_div hB).2 hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt 2 h1
  refine (hn.trans_le (pow_le_pow_right₀ h1.le (Nat.lt_pow_self hm).le)).not_ge ?_
  rw [div_pow, div_le_iff₀ (pow_pos hB _)]
  exact hle n x y hx.le hy.le
