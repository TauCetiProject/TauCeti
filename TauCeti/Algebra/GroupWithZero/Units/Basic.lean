/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
-- `Nat.card` and `Uncountable` occur in the statements below.
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic

/-!
# Units and powers in monoids and groups with zero

Elementary facts about a monoid or group with zero and its units.

A product `a ^ i * a⁻¹ ^ (n - i)`, in which the two exponents are natural numbers adding up to
`n`, is the integer power `a ^ (2 * i - n)`. Such a product is what a diagonal matrix
`diag(a, a⁻¹)` contributes to a monomial of degree `n`, so the identity is the exponent
bookkeeping behind a weight computation. Mathlib splits an integer power as a quotient
(`zpow_sub₀`, `zpow_natCast_sub_natCast₀`) and subtracts natural-number exponents (`pow_sub₀`,
`inv_pow_sub₀`); this is the corresponding statement for the exponents `i` and `n - i` of `a` and
`a⁻¹`.

A monoid with zero with two elements has a trivial unit group: `0` is not a unit, leaving at most
one nonzero element. This is why a field with two elements has no pair of distinct units, hence
none of the invariants indexed by such a pair.

Mathlib's `div_mul_div_cancel₀` cancels `b` in `a / b * (b / c) = a / c` for `b ≠ 0`. The identity
also holds when `b = 0` as long as `a = 0` or `c = 0` then, as for the elapsed time
`max 0 (min t d)` of a time interval of length `d`; this is the companion of Mathlib's
`div_mul_cancel_of_imp`.

Finally, the units of a group with zero are exactly its nonzero elements, so deleting zero from an
infinite or uncountable group with zero leaves infinitely or uncountably many units.

## Main results

* `TauCeti.pow_mul_inv_pow_eq_zpow₀`: `a ^ i * a⁻¹ ^ (n - i) = a ^ (2 * i - n)` for `i ≤ n`.
* `TauCeti.subsingleton_units_of_natCard_eq_two`: a monoid with zero with two elements has a
  trivial unit group.
* `TauCeti.div_mul_div_cancel_of_imp`: `a / b * (b / c) = a / c` when `b = 0` forces `a = 0` or
  `c = 0`.
* `TauCeti.inv_ne_zero_and_inv_eq_iff_mul_eq_one`: `a⁻¹` is a nonzero `b` exactly when
  `a * b = 1`.
* `Units.range_val_eq_compl_zero`: the values of the units of a group with zero are exactly its
  nonzero elements.
* `Units.instInfinite`: the units of an infinite group with zero are infinite.
* `Units.instUncountable`: the units of an uncountable group with zero are uncountable.
-/

public section

namespace TauCeti

/-- **A power of `a` times a power of `a⁻¹` is an integer power of `a`**: for `i ≤ n`, the
exponents `i` and `n - i` combine to `i - (n - i) = 2 * i - n`. -/
theorem pow_mul_inv_pow_eq_zpow₀ {G₀ : Type*} [GroupWithZero G₀] {a : G₀} (ha : a ≠ 0) {i n : ℕ}
    (hi : i ≤ n) : a ^ i * a⁻¹ ^ (n - i) = a ^ (2 * (i : ℤ) - n) := by
  -- the exponent `2 * i - n` is the exponent of `a` minus the exponent of `a⁻¹`
  have hexp : 2 * (i : ℤ) - n = (i : ℤ) - ((n - i : ℕ) : ℤ) := by omega
  rw [hexp, zpow_sub₀ ha, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- **A monoid with zero with two elements has a trivial unit group.** Its single nonzero element
is the only possible value of a unit. -/
theorem subsingleton_units_of_natCard_eq_two {M : Type*} [MonoidWithZero M]
    (h : Nat.card M = 2) : Subsingleton Mˣ := by
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 h
  have : Nontrivial M := ⟨x, y, hxy⟩
  obtain ⟨z, -, huniq⟩ := (Nat.card_eq_two_iff' (0 : M)).1 h
  exact ⟨fun u v ↦ Units.ext ((huniq u u.ne_zero).trans (huniq v v.ne_zero).symm)⟩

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

end TauCeti

namespace Units

/-- The units of a group with zero are exactly its nonzero elements. -/
@[simp]
theorem range_val_eq_compl_zero {G₀ : Type*} [GroupWithZero G₀] :
    Set.range (Units.val : G₀ˣ → G₀) = {0}ᶜ := by
  ext
  simp [← isUnit_iff_ne_zero, IsUnit]

/-- The units of an infinite group with zero form an infinite group. -/
instance instInfinite {G₀ : Type*} [GroupWithZero G₀] [Infinite G₀] : Infinite G₀ˣ :=
  unitsEquivNeZero.infinite_iff.mpr (Set.finite_singleton (0 : G₀)).infinite_compl.to_subtype

/-- Removing zero from an uncountable group with zero leaves uncountably many units. -/
instance instUncountable {G₀ : Type*} [GroupWithZero G₀] [Uncountable G₀] : Uncountable G₀ˣ := by
  refine not_countable_iff.mp fun _ ↦ ?_
  have hc := (Set.countable_range (Units.val : G₀ˣ → G₀)).insert 0
  rw [range_val_eq_compl_zero] at hc
  exact Set.not_countable_univ (α := G₀) (hc.mono fun x _ ↦ eq_or_ne x 0)

end Units
