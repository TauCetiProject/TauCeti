/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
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

A subadditive and submultiplicative power-multiplicative function on a semiring that is at most `1`
on the natural numbers satisfies `f (x + y) ≤ max (f x) (f y)` for commuting `x` and `y`
(`IsPowMul.map_add_le_max_of_commute`). On a commutative semiring it is therefore nonarchimedean
(`IsPowMul.isNonarchimedean_of_forall_natCast_le_one`). This applies to ring seminorms and to
absolute values. The values may lie in any Archimedean linearly ordered strictly ordered semiring
with `ExistsAddOfLE`. The function is not assumed to be nonnegative: this follows, without the
Archimedean property, from a single bound `f (n ^ 2) < n ^ 2` at a natural number `n`
(`IsPowMul.nonneg_of_apply_natCast_sq_lt`).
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

section Nonarchimedean

variable {S : Type*} [Semiring S] [LinearOrder S] [IsStrictOrderedRing S] [ExistsAddOfLE S]

/-- Let `f` be a subadditive, submultiplicative and power-multiplicative function on a semiring,
with values in a linearly ordered strictly ordered semiring with `ExistsAddOfLE`. If
`f (n ^ 2) < n ^ 2` for some natural number `n`, for instance if `f` is at most `1` on the natural
numbers, then `f` is nonnegative. The identity of `ℤ` shows that some such bound is needed. -/
theorem IsPowMul.nonneg_of_apply_natCast_sq_lt {R : Type*} [Semiring R] {f : R → S}
    (hf : IsPowMul f) (hadd : ∀ a b, f (a + b) ≤ f a + f b) (hmul : ∀ a b, f (a * b) ≤ f a * f b)
    {n : ℕ} (hn : f ((n : R) ^ 2) < (n : S) ^ 2) (a : R) : 0 ≤ f a := by
  by_contra! ha
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Nat.cast_zero, hf 0 one_le_two, Nat.cast_zero, zero_pow two_ne_zero] at hn
    exact hn.not_ge (sq_nonneg _)
  -- `f (n * a) ≤ n * f a < 0`, so squaring reverses the inequality.
  have hle : f (n * a) ≤ n * f a := by
    simpa using Finset.le_sum_nonempty_of_subadditive f hadd
      (Finset.nonempty_range_iff.mpr hn0.ne') fun _ ↦ a
  have hneg : (n : S) * f a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg ha.le
  refine lt_irrefl ((n : S) ^ 2 * f a ^ 2) ?_
  calc (n : S) ^ 2 * f a ^ 2 = n * f a * (n * f a) := by
        rw [← (Nat.cast_commute n (f a)).mul_pow, sq]
    _ ≤ f (n * a) * f (n * a) := mul_le_mul_of_nonpos_of_nonpos' hle hle hneg (hle.trans hneg)
    _ = f ((n : R) ^ 2 * a ^ 2) := by
        rw [← sq, ← hf _ one_le_two, (Nat.cast_commute n a).mul_pow]
    _ ≤ f ((n : R) ^ 2) * f a ^ 2 := (hmul _ _).trans_eq (by rw [hf a one_le_two])
    _ < (n : S) ^ 2 * f a ^ 2 := mul_lt_mul_of_pos_right hn <| by
        rw [sq]; exact mul_pos_of_neg_of_neg ha ha

variable [Archimedean S]

/-- **The binomial argument for the ultrametric inequality.** Let `f` be a subadditive,
submultiplicative and power-multiplicative function on a semiring, with values in an Archimedean
linearly ordered strictly ordered semiring with `ExistsAddOfLE`, that is at most `1` on the natural
numbers. Then `f (x + y) ≤ max (f x) (f y)` for commuting `x` and `y`: the binomial
expansion bounds `f (x + y) ^ n` by `(n + 1) * max (f x) (f y) ^ n`, and a linear factor does not
affect the comparison of the bases.

This is the argument of Mathlib's
`IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one`, for multiplicative norms on
division rings. -/
theorem IsPowMul.map_add_le_max_of_commute {R : Type*} [Semiring R] {f : R → S}
    (hf : IsPowMul f) (hadd : ∀ a b, f (a + b) ≤ f a + f b) (hmul : ∀ a b, f (a * b) ≤ f a * f b)
    (hnat : ∀ n : ℕ, f n ≤ 1) {x y : R} (hxy : Commute x y) : f (x + y) ≤ max (f x) (f y) := by
  have h0 (a : R) : 0 ≤ f a :=
    hf.nonneg_of_apply_natCast_sq_lt hadd hmul (n := 2) ((mod_cast hnat (2 ^ 2) :
      f ((2 : ℕ) ^ 2) ≤ 1).trans_lt (by norm_num)) a
  set M := max (f x) (f y)
  have hM : 0 ≤ M := (h0 x).trans (le_max_left _ _)
  have hpow {z : R} (hz : f z ≤ M) (k : ℕ) : f (z ^ k) ≤ M ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hnat 1
    · exact hf z hk ▸ pow_le_pow_left₀ (h0 z) hz k
  refine TauCeti.le_of_forall_pow_le_succ_mul_pow fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← hf _ hn, hxy.add_pow]
  refine (Finset.le_sum_nonempty_of_subadditive f hadd Finset.nonempty_range_add_one _).trans <|
    (Finset.sum_le_card_nsmul _ _ (M ^ n) fun k hk ↦ ?_).trans_eq (by simp [nsmul_eq_mul])
  calc f (x ^ k * y ^ (n - k) * n.choose k)
      ≤ f (x ^ k * y ^ (n - k)) * 1 :=
        (hmul _ _).trans (mul_le_mul_of_nonneg_left (hnat _) (h0 _))
    _ ≤ M ^ k * M ^ (n - k) * 1 := by
        rw [mul_one, mul_one]
        exact (hmul _ _).trans (mul_le_mul (hpow (le_max_left _ _) k) (hpow (le_max_right _ _) _)
          (h0 _) (pow_nonneg hM k))
    _ = M ^ n := by
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hk)]

/-- A subadditive, submultiplicative and power-multiplicative function on a commutative semiring,
with values in an Archimedean linearly ordered strictly ordered semiring with `ExistsAddOfLE`, that
is at most `1` on the natural numbers is nonarchimedean, for instance a power-multiplicative ring
seminorm on a ring of positive characteristic. -/
theorem IsPowMul.isNonarchimedean_of_forall_natCast_le_one {R : Type*} [CommSemiring R] {f : R → S}
    (hf : IsPowMul f) (hadd : ∀ a b, f (a + b) ≤ f a + f b) (hmul : ∀ a b, f (a * b) ≤ f a * f b)
    (hnat : ∀ n : ℕ, f n ≤ 1) : IsNonarchimedean f := fun x y ↦
  hf.map_add_le_max_of_commute hadd hmul hnat (Commute.all x y)

end Nonarchimedean
