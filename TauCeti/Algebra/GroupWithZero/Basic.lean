/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.Coprime

/-!
# Basic lemmas on monoids and groups with zero

In a reduced commutative monoid with zero, powers can be cancelled from annihilation relations:
if `a * b ^ k = 0`, then `a * b = 0`. In any monoid with zero, two elements that are each either
`0` or an `n`-th root of unity are equal once they agree at a nonzero exponent coprime to `n`. In
a group with zero, integer powers of an `n`-th root of unity depend only on the exponent modulo
`n`, `a ^ n * a⁻¹ ^ (n - 1) = a` for every `n ≠ 0`, `a ^ i * a⁻¹ ^ (n - i) = a ^ (2 * i - n)` for
`a ≠ 0` and `i ≤ n`, `a / b * (b / c) = a / c` whenever `b = 0` forces `a = 0` or `c = 0`, and
`a⁻¹ ≠ 0 ∧ a⁻¹ = b` is equivalent to `a * b = 1`. For `t ≠ 0`, an integer `p` and a natural
number `n`, the power of `t` with exponent `n p - n (n - 1)` is `t⁻¹ ^ (n (n - 1)) * (t ^ p) ^ n`,
and this product satisfies a recurrence in `n` that also holds for `t = 0`. In a `MulZeroClass`, two
products with an `if _ then _ else 0` factor agree when the conditions are equivalent and the
products of the branches agree under the condition, and conditions on the two factors of a product
can be dropped when they hold as soon as the product is nonzero.

## Main results

* `TauCeti.mul_eq_zero_of_mul_pow_eq_zero`: in a reduced commutative monoid with zero,
  `a * b ^ k = 0` implies `a * b = 0`.
* `TauCeti.eq_of_pow_eq_of_eq_zero_or_pow_eq_one`: in a monoid with zero, elements that are `0` or
  `n`-th roots of unity are determined by their `f`-th power for `f ≠ 0` coprime to `n`.
* `TauCeti.zpow_eq_zpow_of_modEq`: in a group with zero, if `η ^ n = 1` and `l ≡ m [ZMOD n]`,
  then `η ^ l = η ^ m`.
* `TauCeti.zpow_eq_pow_toNat_div`: in a group with zero, for `t ≠ 0` and `s : ℕ`,
  `t ^ n = t ^ (s + n⁺) / t ^ (s + n⁻)`.
* `TauCeti.zpow_mul_pow_toNat_sub`: in a group with zero, for `t ≠ 0` and integers `a ≤ b`,
  `t ^ a * t ^ (b - a).toNat = t ^ b`.
* `TauCeti.zpow_add_natCast_mul`, `TauCeti.zpow_sub_natCast_mul`: in a group with zero, for
  `t ≠ 0`, `t ^ (m + k * d) = t ^ m * (t ^ d) ^ k` and `t ^ (m - k * d) = t ^ m * (t ^ d)⁻¹ ^ k`.
* `TauCeti.pow_sub_one_eq_one_of_pow_eq_self`: in a right-cancellative monoid with zero, if
  `z ≠ 0` and `z ^ m = z`, then `z ^ (m - 1) = 1`.
* `TauCeti.ne_zero_of_pow_eq`: in a monoid with zero, an element with a power equal to some
  `a ≠ 0, 1` is nonzero.
* `TauCeti.pow_min_eq_pow_of_pow_eq_zero`: in a monoid with zero, if `m ^ e = 0`, then
  `m ^ min n e = m ^ n`.
* `TauCeti.pow_mul_inv_pow_sub_one`: in a group with zero, `a ^ n * a⁻¹ ^ (n - 1) = a` for
  `n ≠ 0`.
* `TauCeti.inv_pow_mul_zpow_pow_succ`: in a group with zero, the product
  `t⁻¹ ^ (n * (n - 1)) * (t ^ p) ^ n` changes by the factor `t ^ (p - 2 * n)` from `n` to `n + 1`.
* `TauCeti.pow_mul_inv_pow_eq_zpow₀`: in a group with zero, `a ^ i * a⁻¹ ^ (n - i) =`
  `a ^ (2 * i - n)` for `a ≠ 0` and `i ≤ n`.
* `TauCeti.div_mul_div_cancel_of_imp`: in a group with zero, `a / b * (b / c) = a / c` when
  `b = 0` forces `a = 0` or `c = 0`.
* `TauCeti.inv_ne_zero_and_inv_eq_iff_mul_eq_one`: in a group with zero, `a⁻¹` is a nonzero `b`
  exactly when `a * b = 1`.
* `TauCeti.eq_of_pow_eq_of_pow_succ_eq`: in a left-cancellative monoid with zero, two elements
  with equal `n`-th and `(n + 1)`-st powers are equal.
* `TauCeti.mul_ite_zero_eq_mul_ite_zero`: `a * (if p then b else 0) = c * (if p' then d else 0)`
  when `p ↔ p'` and `p → a * b = c * d`.
* `TauCeti.ite_zero_mul_ite_zero_eq_mul`: `(if p then a else 0) * (if q then b else 0) = a * b`
  when `p` and `q` hold as soon as `a * b ≠ 0`.
-/

public section

namespace TauCeti

/-- In a reduced commutative monoid with zero, if `a` kills `b ^ k` then `a` kills `b`. -/
theorem mul_eq_zero_of_mul_pow_eq_zero {M : Type*} [CommMonoidWithZero M] [IsReduced M]
    {a b : M} {k : ℕ} (h : a * b ^ k = 0) : a * b = 0 :=
  -- `(a * b) ^ (k + 1)` is a multiple of `a * b ^ k`.
  eq_zero_of_pow_eq_zero (n := k + 1) <| by
    rw [mul_pow, pow_succ a, pow_succ' b, mul_mul_mul_comm, h, mul_zero]

/-- In a monoid with zero, two elements, each either `0` or an `n`-th root of unity, are equal when
they have equal `f`-th powers for some `f ≠ 0` coprime to `n`. -/
theorem eq_of_pow_eq_of_eq_zero_or_pow_eq_one {M : Type*} [MonoidWithZero M]
    {x y : M} {f n : ℕ} (hf0 : f ≠ 0) (hfn : f.Coprime n) (hxy : x ^ f = y ^ f)
    (hx : x = 0 ∨ x ^ n = 1) (hy : y = 0 ∨ y ^ n = 1) : x = y := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [(Nat.coprime_zero_right f).mp hfn, pow_one, pow_one] at hxy
    exact hxy
  have hzero {a : M} (haf : a ^ f = 0) (han : a ^ n = 1) : a = 0 := by
    have h10 : (1 : M) = 0 := by
      rw [← one_pow f, ← han, ← pow_mul, mul_comm, pow_mul, haf, zero_pow hn]
    rw [← mul_one a, h10, mul_zero]
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · rfl
  · exact (hzero (hxy.symm.trans (zero_pow hf0)) hy).symm
  · exact hzero (hxy.trans (zero_pow hf0)) hx
  · exact eq_of_pow_eq_of_pow_eq_one hfn hxy hx hy

/-- In a group with zero, powers of an `n`-th root of unity with exponents congruent modulo `n`
agree. -/
theorem zpow_eq_zpow_of_modEq {G₀ : Type*} [GroupWithZero G₀] {n : ℕ} {η : G₀}
    (hη : η ^ n = 1) {l m : ℤ} (h : l ≡ m [ZMOD n]) : η ^ l = η ^ m := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : l = m := by simpa [Int.ModEq] using h
    rfl
  have h₀ : η ≠ 0 := ne_zero_pow hn (hη ▸ one_ne_zero)
  obtain ⟨c, hc⟩ := h.dvd
  have hm : m = l + n * c := by omega
  simp [hm, zpow_add₀ h₀, zpow_mul, hη]

/-- In a group with zero, an integer power `t ^ n` of `t ≠ 0` is the quotient of natural powers
`t ^ (s + n⁺) / t ^ (s + n⁻)` for every `s : ℕ`, where `n⁺ = n.toNat` and `n⁻ = (-n).toNat`. -/
theorem zpow_eq_pow_toNat_div {G₀ : Type*} [GroupWithZero G₀] {t : G₀} (ht : t ≠ 0) (n : ℤ)
    (s : ℕ) : t ^ n = t ^ (s + n.toNat) / t ^ (s + (-n).toNat) := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ ht]
  congr 1
  push_cast
  omega

/-- In a group with zero, for `t ≠ 0` and integers `a ≤ b`,
`t ^ a * t ^ (b - a).toNat = t ^ b`. -/
theorem zpow_mul_pow_toNat_sub {G₀ : Type*} [GroupWithZero G₀] {t : G₀} (ht : t ≠ 0)
    {a b : ℤ} (hab : a ≤ b) : t ^ a * t ^ (b - a).toNat = t ^ b := by
  rw [← zpow_natCast, ← zpow_add₀ ht, Int.toNat_of_nonneg (sub_nonneg.mpr hab), add_sub_cancel]

/-- In a group with zero, adding `k` steps of length `d` to the exponent of `t ≠ 0` multiplies the
power by `(t ^ d) ^ k`. -/
theorem zpow_add_natCast_mul {G₀ : Type*} [GroupWithZero G₀] {t : G₀} (ht : t ≠ 0) (m d : ℤ)
    (k : ℕ) : t ^ (m + k * d) = t ^ m * (t ^ d) ^ k := by
  rw [zpow_add₀ ht, mul_comm, zpow_mul, zpow_natCast]

/-- In a group with zero, subtracting `k` steps of length `d` from the exponent of `t ≠ 0`
multiplies the power by `(t ^ d)⁻¹ ^ k`. -/
theorem zpow_sub_natCast_mul {G₀ : Type*} [GroupWithZero G₀] {t : G₀} (ht : t ≠ 0) (m d : ℤ)
    (k : ℕ) : t ^ (m - k * d) = t ^ m * (t ^ d)⁻¹ ^ k := by
  rw [sub_eq_add_neg, ← mul_neg, zpow_add_natCast_mul ht, zpow_neg]

/-- In a right-cancellative monoid with zero, if `z ≠ 0` and `z ^ m = z`, then
`z ^ (m - 1) = 1`. -/
theorem pow_sub_one_eq_one_of_pow_eq_self {M : Type*} [MonoidWithZero M] [IsRightCancelMulZero M]
    {z : M} {m : ℕ} (hz : z ≠ 0) (h : z ^ m = z) : z ^ (m - 1) = 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact mul_right_cancel₀ hz (by rw [pow_sub_one_mul hm, h, one_mul])

/-- In a monoid with zero, an element with a power equal to some `a` other than `0` and `1` is
nonzero. The exponent may be any natural number, as `x ^ 0 = 1`. -/
theorem ne_zero_of_pow_eq {M : Type*} [MonoidWithZero M] {x a : M} {n : ℕ} (hx : x ^ n = a)
    (h0 : a ≠ 0) (h1 : a ≠ 1) : x ≠ 0 := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact h1 (hx.symm.trans (pow_zero x))
  exact ne_zero_pow hn (hx.symm ▸ h0)

/-- In a monoid with zero, if `m ^ e = 0`, truncating an exponent at `e` does not change the
power of `m`: `m ^ min n e = m ^ n`. -/
theorem pow_min_eq_pow_of_pow_eq_zero {M : Type*} [MonoidWithZero M] {m : M} {e : ℕ}
    (hm : m ^ e = 0) (n : ℕ) : m ^ min n e = m ^ n := by
  rcases le_total n e with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hm, pow_eq_zero_of_le h hm]

/-- In a group with zero, `a ^ n * a⁻¹ ^ (n - 1) = a` for `n ≠ 0`. There is no hypothesis on `a`:
both sides vanish when `a = 0`. -/
theorem pow_mul_inv_pow_sub_one {G₀ : Type*} [GroupWithZero G₀] (a : G₀) {n : ℕ} (hn : n ≠ 0) :
    a ^ n * a⁻¹ ^ (n - 1) = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hn]
  rw [← mul_pow_sub_one hn a, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]

/-- In a group with zero, the product `t⁻¹ ^ (n * (n - 1)) * (t ^ p) ^ n` changes by the factor
`t ^ (p - 2 * n)` from `n` to `n + 1`. For `t ≠ 0` the product is the power of `t` with exponent
`n * p - n * (n - 1)`. -/
theorem inv_pow_mul_zpow_pow_succ {G₀ : Type*} [GroupWithZero G₀] (t : G₀) (p : ℤ) (n : ℕ) :
    t⁻¹ ^ ((n + 1) * n) * (t ^ p) ^ (n + 1) =
      t⁻¹ ^ (n * (n - 1)) * (t ^ p) ^ n * t ^ (p - 2 * n) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rcases n with _ | _ | n
    · simp
    · rcases eq_or_ne p 0 with rfl | hp
      · simp
      · simp [zero_zpow p hp]
    · simp
  · simp only [← zpow_natCast, inv_zpow', ← zpow_mul, ← zpow_add₀ ht]
    congr 1
    cases n <;> push_cast [Nat.add_sub_cancel] <;> ring

/-- **A power of `a` times a power of `a⁻¹` is an integer power of `a`**: for `a ≠ 0` and `i ≤ n`,
the exponents `i` and `n - i` combine to `i - (n - i) = 2 * i - n`. -/
theorem pow_mul_inv_pow_eq_zpow₀ {G₀ : Type*} [GroupWithZero G₀] {a : G₀} (ha : a ≠ 0) {i n : ℕ}
    (hi : i ≤ n) : a ^ i * a⁻¹ ^ (n - i) = a ^ (2 * (i : ℤ) - n) := by
  have hexp : 2 * (i : ℤ) - n = (i : ℤ) - ((n - i : ℕ) : ℤ) := by omega
  rw [hexp, zpow_sub₀ ha, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- `a / b * (b / c) = a / c`, also for `b = 0` provided `a = 0` or `c = 0` then. This is the
degenerate-case companion of Mathlib's `div_mul_div_cancel₀`, as `div_mul_cancel_of_imp` is of
`div_mul_cancel₀`. -/
theorem div_mul_div_cancel_of_imp {G₀ : Type*} [GroupWithZero G₀] {a b c : G₀}
    (h : b = 0 → a = 0 ∨ c = 0) : a / b * (b / c) = a / c := by
  obtain rfl | hb := eq_or_ne b 0
  · rcases h rfl with rfl | rfl <;> simp
  · exact div_mul_div_cancel₀ hb

/-- In a group with zero, `a⁻¹` is a nonzero element `b` exactly when `a * b = 1`; with the
convention `0⁻¹ = 0`, the condition `a⁻¹ ≠ 0` rules out `a = 0`. -/
theorem inv_ne_zero_and_inv_eq_iff_mul_eq_one {G₀ : Type*} [GroupWithZero G₀] {a b : G₀} :
    a⁻¹ ≠ 0 ∧ a⁻¹ = b ↔ a * b = 1 :=
  ⟨fun ⟨ha, hb⟩ ↦ hb ▸ mul_inv_cancel₀ (inv_eq_zero.not.1 ha), fun h ↦
    ⟨inv_ne_zero (left_ne_zero_of_mul_eq_one h), inv_eq_of_mul_eq_one_right h⟩⟩

/-- In a left-cancellative monoid with zero, two elements with equal `n`-th and `(n + 1)`-st
powers are equal. For example, two ring maps to a field agree on an element once they agree on two
consecutive powers of it. -/
theorem eq_of_pow_eq_of_pow_succ_eq {M : Type*} [MonoidWithZero M] [IsLeftCancelMulZero M]
    {u v : M} {n : ℕ} (h : u ^ n = v ^ n) (h' : u ^ (n + 1) = v ^ (n + 1)) : u = v := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_pow n.succ_ne_zero, eq_comm, pow_eq_zero_iff n.succ_ne_zero] at h'
    exact h'.symm
  · rw [pow_succ, pow_succ, h] at h'
    exact mul_left_cancel₀ (h ▸ pow_ne_zero n hu) h'

/-- Two products `a * (if p then b else 0)` and `c * (if p' then d else 0)` agree when `p ↔ p'`
and `a * b = c * d` under `p`. -/
theorem mul_ite_zero_eq_mul_ite_zero {R : Type*} [MulZeroClass R] {p p' : Prop} [Decidable p]
    [Decidable p'] {a b c d : R} (h : p ↔ p') (habcd : p → a * b = c * d) :
    a * (if p then b else 0) = c * (if p' then d else 0) := by
  by_cases hp : p
  · simpa [hp, h.1 hp] using habcd hp
  · simp [hp, mt h.2 hp]

/-- In a `MulZeroClass`, replacing the factors of `a * b` by zero unless conditions `p` and `q` hold
does not change the product, if both conditions hold whenever `a * b` is nonzero. -/
theorem ite_zero_mul_ite_zero_eq_mul {R : Type*} [MulZeroClass R] {p q : Prop} [Decidable p]
    [Decidable q] {a b : R} (h : a * b ≠ 0 → p ∧ q) :
    (if p then a else 0) * (if q then b else 0) = a * b := by
  rw [ite_zero_mul_ite_zero, ite_eq_left_iff]
  exact fun hpq ↦ (not_imp_comm.1 h hpq).symm

end TauCeti
