/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Collapsing an iterated product of powers into a single product of powers

`Finset.prod_pow_eq_pow_sum` collapses a product of natural powers of one fixed element into a
single power. This file records the analogue for integral powers, in a commutative group and at
a unit of a division commutative monoid (for instance a nonzero element of a commutative group with
zero), and the three substitution rules that follow from it: substituting a family of monomials
into a monomial multiplies the two exponent matrices.

These are the bookkeeping rules behind composing monomial maps in coordinates, where the exponent
matrices may carry natural or integral entries depending on whether the coordinate they act on is
allowed to vanish.

## Main results

* `Finset.prod_zpow_eq_zpow_sum` and `Finset.prod_zpow_eq_zpow_sum_of_isUnit`:
  `∏ i ∈ s, y ^ e i = y ^ ∑ i ∈ s, e i`, in a commutative group and, for a unit `y`, in a division
  commutative monoid.
* `Finset.zpow_prod_zpow_comm` and `Finset.pow_prod_zpow_comm`:
  `(∏ i ∈ s, f i ^ m i) ^ n = ∏ i ∈ s, (f i ^ n) ^ m i` for integral and natural outer exponents
  `n` in a division commutative monoid (with additive counterparts).
* `Finset.prod_Ioc_ite_div_ite_eq_zpow`: for `|k| ≤ N`, the product over `-N < t ≤ N` of `d` to the
  power `[t ≤ k] - [t ≤ 0]` is `d ^ k`.
* `Finset.prod_zpow_mul_eq_prod_of_sq_eq_one`: for `y ^ 2 = 1` and an even exponent sum, the
  factors `y ^ e i` drop out of `∏ i ∈ s, y ^ e i * f i`.
* `Finset.prod_prod_pow`, `Finset.prod_prod_zpow` and `Finset.prod_prod_zpow_pow`: substituting
  monomials into a monomial multiplies the exponent matrices, for the three combinations of
  natural and integral exponents that make sense.
* `Fintype.sq_prod_pow_two_pow_card_pred`: the square of `∏ i, a i ^ 2 ^ (card α - 1)` is
  `∏ i, a i ^ 2 ^ card α`.
-/

public section

namespace Finset

variable {ι κ M G α : Type*}

/-- A product of integral powers of one fixed element of a commutative group collapses to a single
power. This is the integral-exponent analogue of `Finset.prod_pow_eq_pow_sum`. -/
theorem prod_zpow_eq_zpow_sum [CommGroup G] (s : Finset ι) (y : G) (e : ι → ℤ) :
    ∏ i ∈ s, y ^ e i = y ^ ∑ i ∈ s, e i := by
  induction s using Finset.cons_induction <;> simp [zpow_add, *]

/-- A product of integral powers of one fixed unit of a division commutative monoid collapses to a
single power. -/
theorem prod_zpow_eq_zpow_sum_of_isUnit [DivisionCommMonoid α] (s : Finset ι) {y : α}
    (hy : IsUnit y) (e : ι → ℤ) : ∏ i ∈ s, y ^ e i = y ^ ∑ i ∈ s, e i := by
  obtain ⟨u, rfl⟩ := hy
  simpa using congrArg Units.val (prod_zpow_eq_zpow_sum s u e)

/-- Raising a product of integer powers to an integer power commutes the outer exponent past the
inner exponents: `(∏ i ∈ s, f i ^ m i) ^ n = ∏ i ∈ s, (f i ^ n) ^ m i`. -/
@[to_additive /-- Scaling a sum of integer multiples by an integer commutes the outer multiplier
past the inner multipliers: `n • ∑ i ∈ s, m i • f i = ∑ i ∈ s, m i • (n • f i)`. -/]
theorem zpow_prod_zpow_comm [DivisionCommMonoid α] (s : Finset ι) (f : ι → α) (m : ι → ℤ) (n : ℤ) :
    (∏ i ∈ s, f i ^ m i) ^ n = ∏ i ∈ s, (f i ^ n) ^ m i := by
  rw [← prod_zpow]
  exact prod_congr rfl fun i _ ↦ zpow_comm (f i) (m i) n

/-- Raising a product of integer powers to a natural power commutes the outer exponent past the
inner exponents: `(∏ i ∈ s, f i ^ m i) ^ n = ∏ i ∈ s, (f i ^ n) ^ m i`. -/
@[to_additive /-- Scaling a sum of integer multiples by a natural number commutes the outer
multiplier past the inner multipliers: `n • ∑ i ∈ s, m i • f i = ∑ i ∈ s, m i • (n • f i)`. -/]
theorem pow_prod_zpow_comm [DivisionCommMonoid α] (s : Finset ι) (f : ι → α) (m : ι → ℤ) (n : ℕ) :
    (∏ i ∈ s, f i ^ m i) ^ n = ∏ i ∈ s, (f i ^ n) ^ m i := by
  simpa only [zpow_natCast] using zpow_prod_zpow_comm s f m n

/-- For a nonzero `d` and `|k| ≤ N`, the product over the window `-N < t ≤ N` of `d` to the power
`[t ≤ k] - [t ≤ 0]` is `d ^ k`. -/
theorem prod_Ioc_ite_div_ite_eq_zpow {G₀ : Type*} [CommGroupWithZero G₀] {d : G₀} (hd : d ≠ 0)
    {k : ℤ} {N : ℕ} (hk : k.natAbs ≤ N) :
    ∏ t ∈ Ioc (-(N : ℤ)) N, (if t ≤ k then d else 1) / (if t ≤ 0 then d else 1) = d ^ k := by
  have hcard : ∀ m : ℤ, m.natAbs ≤ N → #{t ∈ Ioc (-(N : ℤ)) N | t ≤ m} = m + N := by
    intro m hm
    have : ({t ∈ Ioc (-(N : ℤ)) N | t ≤ m} : Finset ℤ) = Ioc (-(N : ℤ)) m := by
      ext t
      simp only [mem_filter, mem_Ioc]
      omega
    rw [this, Int.card_Ioc]
    omega
  rw [prod_div_distrib, prod_ite, prod_ite]
  simp only [prod_const, one_pow, mul_one]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hd, hcard k hk, hcard 0 (by simp)]
  congr 1
  omega

/-- If `y ^ 2 = 1` and `∑ i ∈ s, e i` is even, the factors `y ^ e i` drop out of
`∏ i ∈ s, y ^ e i * f i`. -/
theorem prod_zpow_mul_eq_prod_of_sq_eq_one [DivisionCommMonoid α] (s : Finset ι) {y : α}
    (hy : y ^ 2 = 1) {e : ι → ℤ} (he : Even (∑ i ∈ s, e i)) (f : ι → α) :
    ∏ i ∈ s, (y ^ e i * f i) = ∏ i ∈ s, f i := by
  obtain ⟨k, hk⟩ := he
  rw [prod_mul_distrib, prod_zpow_eq_zpow_sum_of_isUnit s (.of_pow_eq_one hy two_ne_zero), hk,
    ← Int.two_mul, zpow_mul, zpow_ofNat, hy, one_zpow, one_mul]

/-- Substituting the monomials `∏ b ∈ t, x b ^ e a b` into the monomial with natural exponents
`g` produces the monomial whose exponent matrix is the product `∑ a ∈ s, g a * e a b`. -/
theorem prod_prod_pow [CommMonoid M] (s : Finset ι) (t : Finset κ) (x : κ → M) (e : ι → κ → ℕ)
    (g : ι → ℕ) :
    ∏ a ∈ s, (∏ b ∈ t, x b ^ e a b) ^ g a = ∏ b ∈ t, x b ^ ∑ a ∈ s, g a * e a b := by
  simp_rw [← prod_pow_eq_pow_sum, ← prod_pow, ← pow_mul, mul_comm (g _)]
  exact prod_comm

/-- Substituting the monomials `∏ b ∈ t, y b ^ e a b` in unit coordinates into the monomial
with integral exponents `g` produces the monomial whose exponent matrix is the product
`∑ a ∈ s, g a * e a b`. -/
theorem prod_prod_zpow [DivisionCommMonoid α] (s : Finset ι) (t : Finset κ) {y : κ → α}
    (hy : ∀ b ∈ t, IsUnit (y b)) (e : ι → κ → ℤ) (g : ι → ℤ) :
    ∏ a ∈ s, (∏ b ∈ t, y b ^ e a b) ^ g a = ∏ b ∈ t, y b ^ ∑ a ∈ s, g a * e a b := by
  rw [prod_congr rfl fun b hb ↦ (prod_zpow_eq_zpow_sum_of_isUnit s (hy b hb) _).symm]
  simp_rw [← prod_zpow, ← zpow_mul, mul_comm (g _)]
  exact prod_comm

/-- The mixed case of `Finset.prod_prod_zpow`: monomials with integral exponents in unit
coordinates, substituted into a monomial with natural exponents `g`. -/
theorem prod_prod_zpow_pow [DivisionCommMonoid α] (s : Finset ι) (t : Finset κ) {y : κ → α}
    (hy : ∀ b ∈ t, IsUnit (y b)) (e : ι → κ → ℤ) (g : ι → ℕ) :
    ∏ a ∈ s, (∏ b ∈ t, y b ^ e a b) ^ g a = ∏ b ∈ t, y b ^ ∑ a ∈ s, (g a : ℤ) * e a b := by
  simp_rw [← prod_prod_zpow s t hy e fun a ↦ (g a : ℤ), zpow_natCast]

end Finset

namespace Fintype

/-- The square of the product of the `2 ^ (card α - 1)`-th powers is the product of the
`2 ^ card α`-th powers. -/
theorem sq_prod_pow_two_pow_card_pred {α M : Type*} [Fintype α] [CommMonoid M] (a : α → M) :
    (∏ i, a i ^ (2 ^ (Fintype.card α - 1))) ^ 2 = ∏ i, a i ^ (2 ^ Fintype.card α) := by
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, ← pow_succ]
  congr 2
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)

end Fintype
