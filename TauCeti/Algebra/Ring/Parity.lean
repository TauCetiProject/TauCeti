/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Parity of exponents of `-1`, of negated elements, and of nonzero elements

This file records the identity `a - (-x)^{2n+1} = a + x^{2n+1}` in a ring, which turns a product
of factors `1 - (-q)^{2n+1}` into a product of factors `1 + q^{2n+1}`, and sign cancellations for
powers of `-1` in a monoid with a distributive negation: an even summand of the exponent can be
dropped (for integer exponents in a division monoid, two exponents with even difference give the
same power, and `(-1)^{a - b} = (-1)^a (-1)^b`), two equal powers of `-1` cancel (also against a
further factor, and, in a division monoid, for integer exponents), a power of `-1` in a division
monoid is its own inverse, `((-1)^n)⁻¹ = (-1)^n`, `(-1)^{m + i} (-1)^m = (-1)^i`, and
`(-1)^{m + h} = (-1)^{h - m}` for `m ≤ h`, `(-1)^{k l} = (-1)^k` when `k + l` is even, and the
recursion `(-1)^{C(n + 1, 2)} = (-1)^n (-1)^{C(n, 2)}` of the sign `(-1)^{C(n, 2)}`. It also
records that a power of `-1` moves to the front of a product, that multiplying by a power of
`-1` gives a sign `±1` exactly when the other factor is a sign, and that the signs of `(-a)^n` and
`(-1)^{n - 1}` combine to `-1` for `n ≠ 0`: `(-a)^n (-1)^{n - 1} = -a^n`. Two parity identities
record the signs relating the Hodge star to the exterior derivative and the codifferential:
`(-1)^{m (k + 2) + 1} (-1)^{(l + 1) k} = (-1)^{k + 1}` for `k + 1 + l = m`, and
`(-1)^{k + 1} (-1)^{m (l + 2) + 1} (-1)^{k (l + 1)} = 1` for `k + (l + 1) = m`. For
`n + 1 = s i`, the sign `(-1)^{n s}` has `i`-th power `1`; it is `1` when `s` is even or `i` is odd,
and `-1` when `s` is odd and `i` is even.

Finally, it records that a nonzero even element keeps `2` nonzero: `Even.two_ne_zero_of_ne_zero`.
Combined with `Even.intCast`, a hypothesis `(n : R) ≠ 0` on an even integer `n` yields
`(2 : R) ≠ 0`. A non-square is nonzero (`TauCeti.ne_zero_of_not_isSquare`), and `2 ≠ 0` gives
`-1 ≠ 1` (`TauCeti.neg_one_ne_one_of_two_ne_zero`); together, `-1 ≠ 1` when `2` is a non-square.
-/

public section

namespace TauCeti

/-- `a - (-x)^{2n+1} = a + x^{2n+1}`. -/
theorem sub_neg_pow_odd {R : Type*} [Ring R] (a x : R) (n : ℕ) :
    a - (-x) ^ (2 * n + 1) = a + x ^ (2 * n + 1) := by
  rw [Odd.neg_pow (by simp), sub_neg_eq_add]

section NegOnePow

variable {α : Type*} [Monoid α] [HasDistribNeg α]

/-- An even summand of the exponent of `-1` can be dropped: `(-1)^{a + 2b} = (-1)^a`. -/
@[simp]
theorem neg_one_pow_add_two_mul (a b : ℕ) : (-1 : α) ^ (a + 2 * b) = (-1) ^ a := by
  rw [pow_add, (even_two_mul b).neg_one_pow, mul_one]

/-- Two equal powers of `-1` cancel: `(-1)^a * ((-1)^a * x) = x`. -/
@[simp]
theorem neg_one_pow_mul_neg_one_pow_mul (a : ℕ) (x : α) :
    (-1 : α) ^ a * ((-1) ^ a * x) = x := by
  rw [← mul_assoc, ← pow_add, ← two_mul, (even_two_mul a).neg_one_pow, one_mul]

/-- Two equal powers of `-1` multiply to one: `(-1)^a * (-1)^a = 1`. -/
theorem neg_one_pow_mul_neg_one_pow (a : ℕ) : (-1 : α) ^ a * (-1) ^ a = 1 := by
  simpa only [mul_one] using neg_one_pow_mul_neg_one_pow_mul a (1 : α)

/-- A power of `-1` is its own inverse: `((-1) ^ n)⁻¹ = (-1) ^ n`. -/
@[simp]
theorem inv_neg_one_pow {α : Type*} [DivisionMonoid α] [HasDistribNeg α] (n : ℕ) :
    ((-1 : α) ^ n)⁻¹ = (-1) ^ n := by
  rw [← inv_pow, inv_neg_one]

/-- Two equal integer powers of `-1` multiply to one: `(-1)^k * (-1)^k = 1`. -/
theorem neg_one_zpow_mul_neg_one_zpow {β : Type*} [DivisionMonoid β] [HasDistribNeg β] (k : ℤ) :
    (-1 : β) ^ k * (-1) ^ k = 1 := by
  rw [← (Commute.refl (-1 : β)).mul_zpow, neg_one_mul, neg_neg, one_zpow]

/-- Integer powers of `-1` agree when the difference of the exponents is even. -/
theorem neg_one_zpow_eq_of_even_sub {β : Type*} [DivisionMonoid β] [HasDistribNeg β] {a b : ℤ}
    (h : Even (a - b)) : (-1 : β) ^ a = (-1) ^ b := by
  simp only [neg_one_zpow_eq_ite, Int.even_sub.mp h]

/-- The sign of a difference of integer exponents is the product of the signs:
`(-1)^{a - b} = (-1)^a * (-1)^b`. -/
theorem neg_one_zpow_sub {β : Type*} [DivisionMonoid β] [HasDistribNeg β] (a b : ℤ) :
    (-1 : β) ^ (a - b) = (-1) ^ a * (-1) ^ b := by
  simp only [neg_one_zpow_eq_ite, Int.even_sub]
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb]

/-- Multiplying `(-1)^{m + i}` by `(-1)^m` leaves `(-1)^i`. -/
theorem neg_one_pow_add_mul_neg_one_pow (m i : ℕ) : (-1 : α) ^ (m + i) * (-1) ^ m = (-1) ^ i := by
  rw [add_comm, pow_add, mul_assoc, ← pow_add, ← two_mul, (even_two_mul m).neg_one_pow, mul_one]

/-- When `m ≤ h`, the signs `(-1)^{m + h}` and `(-1)^{h - m}` agree, since the exponents differ
by `2 * m`. -/
theorem neg_one_pow_add_eq_sub {m h : ℕ} (hm : m ≤ h) : (-1 : α) ^ (m + h) = (-1) ^ (h - m) := by
  have hexp : m + h = (h - m) + 2 * m := by omega
  rw [hexp, neg_one_pow_add_two_mul]

/-- When `k + l` is even, `k * l` has the parity of `k`: `(-1)^{k l} = (-1)^k`. -/
theorem neg_one_pow_mul_eq_neg_one_pow_of_even_add {k l : ℕ} (h : Even (k + l)) :
    (-1 : α) ^ (k * l) = (-1) ^ k := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [(hk.mul_right l).neg_one_pow, hk.neg_one_pow]
  · have hl : Odd l := Nat.not_even_iff_odd.1 fun hl ↦ Nat.not_even_iff_odd.2 hk
      ((Nat.even_add.1 h).2 hl)
    rw [(hk.mul hl).neg_one_pow, hk.neg_one_pow]

/-- The sign `(-1)^{C(n, 2)}` changes by `(-1)^n` from `n` to `n + 1`, since
`C(n + 1, 2) = n + C(n, 2)`. -/
theorem neg_one_pow_add_one_choose_two (n : ℕ) :
    (-1 : α) ^ (n + 1).choose 2 = (-1) ^ n * (-1) ^ n.choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, pow_add]

/-- A power of `-1` moves to the front past any element:
`z * ((-1)^n * w) = (-1)^n * (z * w)`. -/
theorem mul_neg_one_pow_mul (z : α) (n : ℕ) (w : α) : z * ((-1) ^ n * w) = (-1) ^ n * (z * w) :=
  ((Commute.neg_one_right z).pow_right n).left_comm w

/-- Two factors of `(-1) ^ b` and `(-1) ^ c` are absorbed by the sign `(-1) ^ (a + b + c)`. -/
theorem neg_one_pow_mul_mul_eq {a b c : ℕ} (x y : α) :
    (-1 : α) ^ a * (x * y) = (-1) ^ (a + b + c) * ((-1) ^ b * x) * ((-1) ^ c * y) := by
  rw [add_assoc, pow_add, mul_assoc, mul_assoc, mul_assoc, mul_neg_one_pow_mul x,
    ← mul_assoc ((-1 : α) ^ b), ← pow_add, neg_one_pow_mul_neg_one_pow_mul]

/-- Multiplying by a power of `-1` preserves signs: `(-1)^n * μ = ±1` if and only if `μ = ±1`. -/
theorem neg_one_pow_mul_eq_or_iff {μ : α} (n : ℕ) :
    (-1 : α) ^ n * μ = 1 ∨ (-1 : α) ^ n * μ = -1 ↔ μ = 1 ∨ μ = -1 := by
  rcases neg_one_pow_eq_or α n with h | h <;> simp [h, neg_eq_iff_eq_neg, or_comm]

/-- The signs `(-1) ^ n` of `(-a) ^ n` and `(-1) ^ (n - 1)` combine to `-1` for `n ≠ 0`, since
`n + (n - 1)` is odd: `(-a) ^ n * (-1) ^ (n - 1) = -a ^ n`. -/
theorem neg_pow_mul_neg_one_pow_sub_one (a : α) {n : ℕ} (hn : n ≠ 0) :
    (-a) ^ n * (-1) ^ (n - 1) = -a ^ n := by
  rw [neg_pow', mul_assoc, ← pow_add, Odd.neg_one_pow ⟨n - 1, by omega⟩, mul_neg_one]

/-- For `k + 1 + l = m`, the signs `(-1)^{m (k + 2) + 1}` and `(-1)^{(l + 1) k}` combine to
`(-1)^{k + 1}`; this is the sign relating `⋆d*` to `d⋆` for the Hodge star and codifferential. -/
theorem neg_one_pow_mul_neg_one_pow_eq_neg_one_pow_add_one {k l m : ℕ} (hkl : k + 1 + l = m) :
    (-1 : α) ^ (m * (k + 2) + 1) * (-1) ^ ((l + 1) * k) = (-1) ^ (k + 1) := by
  subst hkl
  rw [← pow_add]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one]
  tauto

/-- For `k + (l + 1) = m`, the signs `(-1)^{k + 1}`, `(-1)^{m (l + 2) + 1}` and `(-1)^{k (l + 1)}`
multiply to `1`; this is the sign relating `⋆d` to `d*⋆` for the Hodge star and codifferential. -/
theorem neg_one_pow_mul_neg_one_pow_mul_neg_one_pow_eq_one {k l m : ℕ} (hkl : k + (l + 1) = m) :
    (-1 : α) ^ (k + 1) * (-1) ^ (m * (l + 2) + 1) * (-1) ^ (k * (l + 1)) = 1 := by
  subst hkl
  rw [← pow_add, ← pow_add]
  refine Even.neg_one_pow ?_
  simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one]
  tauto

variable (α) in
/-- If `n + 1 = s i`, then the sign `(-1)^{n s}` has `i`-th power `1`, since `n (n + 1)` is even. -/
theorem neg_one_pow_mul_pow_eq_one {n s i : ℕ} (h : n + 1 = s * i) :
    ((-1 : α) ^ (n * s)) ^ i = 1 := by
  rw [← pow_mul, mul_assoc, ← h, (Nat.even_mul_succ_self n).neg_one_pow]

variable (α) in
/-- If `n + 1 = s i` with `s` even or `i` odd, then `(-1)^{n s} = 1`. -/
theorem neg_one_pow_mul_eq_one_of_even_or_odd {n s i : ℕ} (h : n + 1 = s * i)
    (hsi : Even s ∨ Odd i) : (-1 : α) ^ (n * s) = 1 := by
  refine Even.neg_one_pow ?_
  rcases Nat.even_or_odd s with hs | hs
  · exact hs.mul_left n
  · have : Odd (n + 1) := h ▸ hs.mul (hsi.resolve_left (Nat.not_even_iff_odd.2 hs))
    exact Even.mul_right (by simpa [parity_simps] using this) s

variable (α) in
/-- If `n + 1 = s i` with `s` odd and `i` even, then `(-1)^{n s} = -1`. -/
theorem neg_one_pow_mul_eq_neg_one_of_odd_of_even {n s i : ℕ} (h : n + 1 = s * i) (hs : Odd s)
    (hi : Even i) : (-1 : α) ^ (n * s) = -1 := by
  have : Even (n + 1) := h ▸ hi.mul_left s
  exact Odd.neg_one_pow (Odd.mul (by simpa [parity_simps] using this) hs)

end NegOnePow

/-- A non-square is nonzero, since `0 = 0 * 0` is a square. -/
theorem ne_zero_of_not_isSquare {M : Type*} [MulZeroClass M] {a : M} (h : ¬IsSquare a) : a ≠ 0 :=
  fun ha ↦ h (ha ▸ IsSquare.zero)

/-- If `2 ≠ 0`, then `-1 ≠ 1`: otherwise `2 = 1 + 1 = -1 + 1 = 0`. -/
theorem neg_one_ne_one_of_two_ne_zero {R : Type*} [AddGroupWithOne R] (h : (2 : R) ≠ 0) :
    (-1 : R) ≠ 1 :=
  fun h₁ ↦ h (by rw [← one_add_one_eq_two]; nth_rw 1 [← h₁]; exact neg_add_cancel 1)

end TauCeti

/-- **A nonzero even element forces `2` to be nonzero**: it is `2` times something, so a vanishing
`2` would make it vanish too. -/
theorem Even.two_ne_zero_of_ne_zero {R : Type*} [NonAssocSemiring R] {x : R} (hx : Even x)
    (h : x ≠ 0) : (2 : R) ≠ 0 := by
  obtain ⟨y, rfl⟩ := hx
  exact fun h₂ ↦ h (by rw [← two_mul, h₂, zero_mul])

end
