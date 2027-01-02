/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Tactic.FieldSimp

/-!
# Power comparisons in ordered monoids with zero

This file collects power-comparison lemmas for nonnegative elements of a linearly ordered monoid
with zero and divisibility rigidity in discrete archimedean ordered groups with zero:

* a comparison `x ^ m ≤ y ^ n` depends only on the ratio `m : n`
  (`TauCeti.pow_le_pow_iff_of_mul_eq`), so that in a finite family `c` with positive weights `d`
  some `c i` has the largest normalised value `c i ^ (1 / d i)`, a comparison stated without roots
  (`TauCeti.exists_forall_pow_le_pow_and_forall_lt_pow_lt_pow`);
* replacing the base `c ≥ 0` by `max 1 c ≥ 1` allows raising the exponent (`c ^ m ≤ max 1 c ^ n`
  for `m ≤ n`) and re-basing shifted or rescaled geometric bounds (`c ^ m ≤ (max 1 c ^ k) ^ n`
  for `m ≤ k * n`);
* trading one factor `c` for two factors `b ≥ 0` with `c ≤ b ^ 2` does not decrease
  `c ^ s * b ^ (L - 2 * s)`; this needs only a preorder. In a linearly ordered semifield, this
  bounds the weight of a trace word in the Füredi–Komlós enumeration;
* a strict comparison `c * a ^ k < d * b ^ k` with `0 ≤ a ≤ b` and `0 < b` persists for all
  larger exponents, which propagates an explicit base case to all large `n`;
* in a `MulArchimedean` `LinearOrderedCommGroupWithZero` admitting a largest element strictly
  below `1`, no nonzero element other than `1` is a `k`-th power for arbitrarily large `k : ℕ`
  (`TauCeti.eq_one_of_forall_exists_le_pow_eq`).

## Main results

* `TauCeti.pow_le_max_pow_pow`: `t ^ n ≤ max (t ^ p) (t ^ q)` for `0 ≤ t` and
  `min p q ≤ n ≤ max p q`.
* `TauCeti.pow_le_pow_iff_of_mul_eq`: `x ^ m ≤ y ^ n ↔ x ^ m' ≤ y ^ n'` when the exponent pairs
  `(m, n)` and `(m', n')` are proportional.
* `TauCeti.mul_lt_pow_of_pow_le`: if `a < 1`, `w < p` and `0 < a ^ w`, then
  `m ^ p ≤ (a ^ w) ^ (p - 1)` implies `a * m < a ^ w`.
* `TauCeti.exists_forall_pow_le_pow_and_forall_lt_pow_lt_pow`: in a finite linearly ordered family
  of nonnegative `c i` with weights `d i ≠ 0`, there is a first index at which `c i ^ (1 / d i)` is
  largest.
* `TauCeti.pow_le_max_one_pow`: `c ^ m ≤ max 1 c ^ n` for `0 ≤ c` and `m ≤ n`.
* `TauCeti.pow_le_max_one_pow_pow`: `c ^ m ≤ (max 1 c ^ k) ^ n` for `0 ≤ c` and `m ≤ k * n`.
* `TauCeti.zpow_le_max_endpoints`, `TauCeti.min_endpoints_le_zpow`: on a positive interval, an
  integer power is bounded above by the larger and below by the smaller of its endpoint values.
* `TauCeti.subsingleton_setOf_mul_zpow_eq`: two weighted integer powers `a ρ ^ i` and `b ρ ^ k`
  with `i ≠ k` and `a ≠ 0` agree at most at one positive `ρ`.
* `TauCeti.mul_mul_pow_le_sq_mul_pow`: `a * (r * b) ^ n ≤ (r ^ 2 * b) ^ n` when `a ≤ r ^ n` and
  `0 ≤ r * b`.
* `TauCeti.le_one_sup_of_pow_le_pow_mul`: if `n < m` and `x ^ m ≤ x ^ n * K`, then `x ≤ 1 ⊔ K`.
* `TauCeti.pow_mul_le_mul_pow_of_mul_pow_le`: if `κ * c ^ m ≤ s ^ (n * (n - 1))` and
  `c ≤ κ ^ (n + 1)`, for `0 ≤ c ≤ 1`, `0 ≤ κ`, `0 ≤ s` and `m, n ≠ 0`, then
  `c ^ m * s ≤ κ * s ^ n`.
* `TauCeti.pow_mul_pow_sub_two_mul_le`: for `0 ≤ c ≤ b ^ 2` and `0 ≤ b`, the product
  `c ^ s * b ^ (L - 2 * s)` does not increase with `s` while `2 * s ≤ L`.
* `TauCeti.mul_pow_lt_mul_pow_of_le`: `c * a ^ k < d * b ^ k` implies `c * a ^ m < d * b ^ m`
  for `k ≤ m`, `0 ≤ c`, `0 ≤ a ≤ b` and `0 < b`.
* `TauCeti.mul_inv_pow_add_lt_inv_pow_iff`: for `0 < b`, `c * b⁻¹ ^ (n + k) < b⁻¹ ^ n` holds
  if and only if `c < b ^ k`.
* `TauCeti.pow_mul_pow_sub_le_mul_pow_div_pow`: for `0 ≤ c ≤ b ^ 2`, `c ≤ A ^ 2 / m`,
  `0 ≤ b ≤ A * γ ^ 2` and `m > 0`, a word of length `L` with `e` distinct edges, `2 * e ≤ L`, and
  `1 ≤ t ≤ e + 1` vertices has weight `c ^ e * b ^ (L - 2 * e)` at most
  `m * A ^ L * (γ ^ (2 * (L + 2 - 2 * t)) / m ^ t)`.
* `TauCeti.eq_one_of_forall_exists_le_pow_eq`: in a `MulArchimedean`
  `LinearOrderedCommGroupWithZero Γ` admitting a largest element strictly below `1`, a nonzero
  element that is a `k`-th power for arbitrarily large `k : ℕ` equals `1`.
-/

public section

namespace TauCeti

/-- In a linearly ordered monoid with zero, raising both sides of `x ^ m ≤ y ^ n` to a nonzero
power does not change it, so for nonnegative `x` and `y` the comparison depends only on the ratio
of the exponents: if `(m, n)` and `(m', n')` are proportional, with
`m * c = m' * c'` and `n * c = n' * c'` for nonzero `c` and `c'`, then
`x ^ m ≤ y ^ n ↔ x ^ m' ≤ y ^ n'`. -/
theorem pow_le_pow_iff_of_mul_eq {M₀ : Type*} [MonoidWithZero M₀] [LinearOrder M₀]
    [ZeroLEOneClass M₀] [PosMulStrictMono M₀] [MulPosMono M₀] {x y : M₀} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {m n m' n' c c' : ℕ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hm : m * c = m' * c')
    (hn : n * c = n' * c') : x ^ m ≤ y ^ n ↔ x ^ m' ≤ y ^ n' := by
  calc x ^ m ≤ y ^ n ↔ (x ^ m) ^ c ≤ (y ^ n) ^ c :=
        (pow_le_pow_iff_left₀ (pow_nonneg hx _) (pow_nonneg hy _) hc).symm
    _ ↔ (x ^ m') ^ c' ≤ (y ^ n') ^ c' := by simp only [← pow_mul, hm, hn]
    _ ↔ x ^ m' ≤ y ^ n' := pow_le_pow_iff_left₀ (pow_nonneg hx _) (pow_nonneg hy _) hc'

/-- For `a < 1` and `w < p`, a bound on the `p`-th power of `m` gives a strict bound on
`a * m`, since `a ^ p < a ^ w` when `a` is positive. -/
theorem mul_lt_pow_of_pow_le {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
    {a m : Γ₀} {p w : ℕ} (ha : a < 1) (hw : w < p) (hpos : 0 < a ^ w)
    (hm : m ^ p ≤ (a ^ w) ^ (p - 1)) : a * m < a ^ w := by
  rcases eq_or_ne a 0 with h0 | h0
  · rw [h0, zero_mul]
    exact h0 ▸ hpos
  refine lt_of_pow_lt_pow_left₀ p zero_le ?_
  rw [mul_pow]
  calc
    _ ≤ a ^ p * (a ^ w) ^ (p - 1) := mul_le_mul' le_rfl hm
    _ < a ^ w * (a ^ w) ^ (p - 1) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr h0) ha hw)
        (pow_pos hpos _)
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]

/-- **The first largest normalised value.** Let `c i ≥ 0` be a nonempty finite family in a linearly
ordered monoid with zero, with a linearly ordered index set, and let `d i ≠ 0` be natural numbers.
There is a first index `i₀` at which `c i ^ (1 / d i)` is largest. The comparison of
`c i ^ (1 / d i)` with `c j ^ (1 / d j)` is stated without roots, as the comparison of `c i ^ d j`
with `c j ^ d i`. -/
theorem exists_forall_pow_le_pow_and_forall_lt_pow_lt_pow {ι M₀ : Type*} [LinearOrder ι] [Finite ι]
    [Nonempty ι] [MonoidWithZero M₀] [LinearOrder M₀] [ZeroLEOneClass M₀] [PosMulStrictMono M₀]
    [MulPosMono M₀] {c : ι → M₀} (hc : ∀ i, 0 ≤ c i) {d : ι → ℕ} (hd : ∀ i, d i ≠ 0) :
    ∃ i₀, (∀ i, c i ^ d i₀ ≤ c i₀ ^ d i) ∧ ∀ i < i₀, c i ^ d i₀ < c i₀ ^ d i := by
  have := Fintype.ofFinite ι
  -- compare the powers `c i ^ (N / d i)`, for the product `N` of all `d i`
  let k (i : ι) : ℕ := ∏ j ∈ Finset.univ.erase i, d j
  have hk (i : ι) : d i * k i = ∏ j, d j := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hk0 (i : ι) : k i ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hd j
  have key (i j : ι) : c i ^ d j ≤ c j ^ d i ↔ c i ^ k i ≤ c j ^ k j :=
    pow_le_pow_iff_of_mul_eq (hc i) (hc j) (mul_ne_zero (hk0 i) (hk0 j))
      (Finset.prod_ne_zero_iff.2 fun j _ => hd j) (by rw [mul_left_comm, hk])
      (by rw [← mul_assoc, hk, mul_comm])
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => c i ^ k i) Finset.univ_nonempty
  have hne : (Finset.univ.filter fun i => ∀ l, c l ^ k l ≤ c i ^ k i).Nonempty :=
    ⟨j, by simpa using hj⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ id hne
  simp only [Finset.mem_filter_univ, id] at hi₀ hmin
  exact ⟨i₀, fun i => (key i i₀).2 (hi₀ i), fun i hi => lt_of_not_ge fun h =>
    hi.not_ge (hmin i fun l => (hi₀ l).trans ((key i₀ i).1 h))⟩

/-- For a nonnegative base, a power is bounded by the larger of the two endpoint powers. -/
theorem pow_le_max_pow_pow {M₀ : Type*} [MonoidWithZero M₀] [LinearOrder M₀] [PosMulMono M₀]
    {t : M₀} (ht : 0 ≤ t) {p q n : ℕ} (h₁ : min p q ≤ n)
    (h₂ : n ≤ max p q) : t ^ n ≤ max (t ^ p) (t ^ q) := by
  rcases le_total t 1 with h | h
  · rcases min_le_iff.1 h₁ with hp | hq
    · exact le_max_of_le_left (pow_le_pow_of_le_one ht h hp)
    · exact le_max_of_le_right (pow_le_pow_of_le_one ht h hq)
  · have hmono : Monotone (fun k : ℕ ↦ t ^ k) := by
      apply monotone_nat_of_le_succ
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih =>
        rw [pow_succ' t k, pow_succ' t (k + 1)]
        exact mul_le_mul_of_nonneg_left ih ht
    exact (hmono h₂).trans hmono.map_max.le

/-- For a nonnegative element `c` of a linearly ordered monoid with zero and exponents `m ≤ n`,
`c ^ m ≤ max 1 c ^ n`. -/
theorem pow_le_max_one_pow {M₀ : Type*} [MonoidWithZero M₀] [LinearOrder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] [MulPosMono M₀]
    {c : M₀} (hc : 0 ≤ c) {m n : ℕ} (hmn : m ≤ n) :
    c ^ m ≤ max 1 c ^ n :=
  (pow_le_pow_left₀ hc (le_max_right 1 c) m).trans (pow_le_pow_right₀ (le_max_left 1 c) hmn)

/-- For a nonnegative element `c` of a linearly ordered monoid with zero and `m ≤ k * n`,
`c ^ m ≤ (max 1 c ^ k) ^ n`. This re-bases shifted or rescaled geometric bounds such as
`c ^ (n + 2) ≤ (max 1 c ^ 2) ^ (n + 1)` back to exponent `n`. -/
theorem pow_le_max_one_pow_pow {M₀ : Type*} [MonoidWithZero M₀] [LinearOrder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] [MulPosMono M₀]
    {c : M₀} (hc : 0 ≤ c) {k m n : ℕ} (h : m ≤ k * n) :
    c ^ m ≤ (max 1 c ^ k) ^ n := by
  rw [← pow_mul]
  exact pow_le_max_one_pow hc h

/-- On a positive interval, every integer power is bounded by the larger endpoint power. -/
theorem zpow_le_max_endpoints {G₀ : Type*} [GroupWithZero G₀] [LinearOrder G₀]
    [PosMulMono G₀] [MulPosMono G₀] {r ρ s : G₀} (hr : 0 < r) (hrρ : r ≤ ρ) (hρs : ρ ≤ s)
    (n : ℤ) : ρ ^ n ≤ max (r ^ n) (s ^ n) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact le_max_of_le_right (pow_le_pow_left₀ (hr.le.trans hrρ) hρs k)
  | negSucc k =>
    have := PosMulMono.toPosMulReflectLT (α := G₀)
    have := MulPosMono.toMulPosReflectLT (α := G₀)
    simp only [zpow_negSucc, ← inv_pow]
    exact le_max_of_le_left
      (pow_le_pow_left₀ (inv_nonneg.2 (hr.le.trans hrρ)) (inv_anti₀ hr hrρ) _)

/-- On a positive interval, every integer power is bounded below by the smaller endpoint power. -/
theorem min_endpoints_le_zpow {G₀ : Type*} [GroupWithZero G₀] [LinearOrder G₀]
    [PosMulMono G₀] [MulPosMono G₀] {r ρ s : G₀} (hr : 0 < r) (hrρ : r ≤ ρ) (hρs : ρ ≤ s)
    (n : ℤ) : min (r ^ n) (s ^ n) ≤ ρ ^ n := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact min_le_of_left_le (pow_le_pow_left₀ hr.le hrρ k)
  | negSucc k =>
    have := PosMulMono.toPosMulReflectLT (α := G₀)
    have := MulPosMono.toMulPosReflectLT (α := G₀)
    simp only [zpow_negSucc, ← inv_pow]
    exact min_le_of_right_le (pow_le_pow_left₀ (inv_nonneg.2 (hr.le.trans (hrρ.trans hρs)))
      (inv_anti₀ (hr.trans_le hrρ) hρs) _)

/-- Two weighted integer powers `a ρ ^ i` and `b ρ ^ k` with `i ≠ k` and `a ≠ 0` agree at most at
one positive `ρ`: there `ρ ^ (i - k) = a⁻¹ * b`, which determines `ρ`. -/
theorem subsingleton_setOf_mul_zpow_eq {G₀ : Type*} [GroupWithZero G₀] [LinearOrder G₀]
    [PosMulStrictMono G₀] [MulPosMono G₀] {a b : G₀} {i k : ℤ} (hik : i ≠ k) (ha : a ≠ 0) :
    {ρ : G₀ | 0 < ρ ∧ a * ρ ^ i = b * ρ ^ k}.Subsingleton := by
  have key {τ : G₀} (hτ : 0 < τ) (h : a * τ ^ i = b * τ ^ k) : τ ^ (i - k) = a⁻¹ * b := by
    rw [eq_inv_mul_iff_mul_eq₀ ha, zpow_sub₀ hτ.ne', ← mul_div_assoc, h,
      mul_div_cancel_right₀ _ (zpow_ne_zero _ hτ.ne')]
  rintro ρ ⟨hρ, hρik⟩ σ ⟨hσ, hσik⟩
  exact (zpow_left_inj₀ hρ.le hσ.le (sub_ne_zero.2 hik)).1 ((key hρ hρik).trans (key hσ hσik).symm)

/-- In a preordered commutative monoid with zero, if `a ≤ r ^ n` and `0 ≤ r * b`, then
`a * (r * b) ^ n ≤ (r ^ 2 * b) ^ n`. -/
theorem mul_mul_pow_le_sq_mul_pow {M₀ : Type*} [CommMonoidWithZero M₀] [Preorder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] {a r b : M₀} {n : ℕ}
    (ha : a ≤ r ^ n) (hb : 0 ≤ r * b) :
    a * (r * b) ^ n ≤ (r ^ 2 * b) ^ n := by
  have := PosMulMono.toMulPosMono (α := M₀)
  calc a * (r * b) ^ n
      ≤ r ^ n * (r * b) ^ n := mul_le_mul_of_nonneg_right ha (pow_nonneg hb _)
    _ = (r ^ 2 * b) ^ n := by rw [← mul_pow, sq, mul_assoc]

/-- If `n < m` and `x ^ m ≤ x ^ n * K` in a linearly ordered monoid with zero with strict left
multiplication by positive elements, then `x ≤ 1 ⊔ K`. -/
theorem le_one_sup_of_pow_le_pow_mul {M₀ : Type*} [MonoidWithZero M₀] [LinearOrder M₀]
    [ZeroLEOneClass M₀] [PosMulStrictMono M₀]
    {x K : M₀} {n m : ℕ} (hnm : n < m) (h : x ^ m ≤ x ^ n * K) : x ≤ 1 ⊔ K := by
  obtain hx | hx := le_or_gt x 1
  · exact le_sup_of_le_left hx
  · refine le_sup_of_le_right (le_of_mul_le_mul_left ?_ (pow_pos (zero_le_one.trans_lt hx) n))
    calc x ^ n * x = x ^ (n + 1) := (pow_succ x n).symm
      _ ≤ x ^ m := pow_le_pow_right₀ hx.le hnm
      _ ≤ x ^ n * K := h

/-- In a linearly ordered commutative monoid with zero with strict multiplication by positive
elements, let `0 ≤ c ≤ 1`, `0 ≤ κ`, `0 ≤ s` and let `m` and `n` be nonzero. If `s ^ (n * (n - 1))`
is at least `κ * c ^ m`, and `c ≤ κ ^ (n + 1)`, then `c ^ m * s ≤ κ * s ^ n`. -/
theorem pow_mul_le_mul_pow_of_mul_pow_le {M₀ : Type*} [CommMonoidWithZero M₀] [LinearOrder M₀]
    [PosMulStrictMono M₀] {c κ s : M₀} {m n : ℕ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hm : m ≠ 0) (hn : n ≠ 0) (hcκ : c ≤ κ ^ (n + 1))
    (h : κ * c ^ m ≤ s ^ (n * (n - 1))) : c ^ m * s ≤ κ * s ^ n := by
  have := PosMulStrictMono.toMulPosStrictMono (α := M₀)
  have : ZeroLEOneClass M₀ := ⟨hc.trans hc1⟩
  by_contra! hlt
  have h1 : κ * s ^ (n - 1) < c ^ m := by
    refine lt_of_mul_lt_mul_right ?_ hs
    rwa [mul_assoc, pow_sub_one_mul hn]
  obtain rfl | hn1 := eq_or_ne n 1
  · have hκc : κ < c ^ m := by simpa using h1
    refine (hκc.trans_le (pow_le_of_le_one hc hc1 hm)).not_ge (hcκ.trans ?_)
    exact pow_le_of_le_one hκ (hκc.le.trans (pow_le_one₀ hc hc1)) (by omega)
  have h2 : κ ^ (n + 1) * c ^ m < c ^ (m * (n - 1)) * c ^ m := by
    calc κ ^ (n + 1) * c ^ m = κ ^ n * (κ * c ^ m) := by rw [pow_succ, mul_assoc]
      _ ≤ κ ^ n * s ^ (n * (n - 1)) := mul_le_mul_of_nonneg_left h (pow_nonneg hκ n)
      _ = (κ * s ^ (n - 1)) ^ n := by rw [mul_pow, ← pow_mul, mul_comm n]
      _ < (c ^ m) ^ n := pow_lt_pow_left₀ h1 (mul_nonneg hκ (pow_nonneg hs _)) hn
      _ = c ^ (m * (n - 1)) * c ^ m := by rw [pow_mul, pow_sub_one_mul hn]
  refine (hcκ.trans_lt (lt_of_mul_lt_mul_right h2 (pow_nonneg hc m))).not_ge ?_
  exact pow_le_of_le_one hc hc1 (Nat.mul_ne_zero hm (by omega))

/-- Trading one factor `c` for two factors `b`: in an ordered monoid with zero, if
`0 ≤ c ≤ b ^ 2` and `0 ≤ b`, then `c ^ s * b ^ (L - 2 * s) ≤ c ^ r * b ^ (L - 2 * r)` for
`r ≤ s` and `2 * s ≤ L`. -/
theorem pow_mul_pow_sub_two_mul_le {M₀ : Type*} [MonoidWithZero M₀] [Preorder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] [MulPosMono M₀] {b c : M₀} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcb : c ≤ b ^ 2) {r s L : ℕ} (hrs : r ≤ s) (hs : 2 * s ≤ L) :
    c ^ s * b ^ (L - 2 * s) ≤ c ^ r * b ^ (L - 2 * r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  calc c ^ (r + d) * b ^ (L - 2 * (r + d)) = c ^ r * (c ^ d * b ^ (L - 2 * (r + d))) := by
        rw [pow_add, mul_assoc]
    _ ≤ c ^ r * ((b ^ 2) ^ d * b ^ (L - 2 * (r + d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hcb d)
          (pow_nonneg hb _)) (pow_nonneg hc r)
    _ = c ^ r * b ^ (L - 2 * r) := by
        rw [← pow_mul, ← pow_add]
        congr 2
        omega

/-- A strict comparison `c * a ^ k < d * b ^ k` persists for all larger exponents when
`0 ≤ a ≤ b`, `0 < b` and `0 ≤ c`: in an ordered monoid with zero, each further factor `a` on the
left is at most the factor `b` on the right. -/
theorem mul_pow_lt_mul_pow_of_le {M₀ : Type*} [MonoidWithZero M₀] [Preorder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] [MulPosStrictMono M₀] {a b c d : M₀} {k m : ℕ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hk : k ≤ m)
    (h : c * a ^ k < d * b ^ k) : c * a ^ m < d * b ^ m := by
  induction m, hk using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hab (mul_nonneg hc (pow_nonneg ha _))).trans_lt
      (mul_lt_mul_of_pos_right ih hb)

/-- In a partially ordered group with zero where right multiplication by positive elements
reflects `<`, for `0 < b`, `c * b⁻¹ ^ (n + k) < b⁻¹ ^ n` holds if and only if `c < b ^ k`. -/
theorem mul_inv_pow_add_lt_inv_pow_iff {G₀ : Type*} [GroupWithZero G₀] [PartialOrder G₀]
    [MulPosReflectLT G₀] {b c : G₀} (hb : 0 < b) (n k : ℕ) :
    c * b⁻¹ ^ (n + k) < b⁻¹ ^ n ↔ c < b ^ k := by
  have := MulPosReflectLT.toMulPosStrictMono G₀
  have h1 : (0 : G₀) < 1 := by simpa [hb.ne'] using Right.mul_pos hb (Right.inv_pos.2 hb)
  have hpow : ∀ {x : G₀}, 0 < x → ∀ m : ℕ, 0 < x ^ m := fun {x} hx m ↦ by
    induction m with
    | zero => simpa using h1
    | succ m ih => rw [pow_succ]; exact Right.mul_pos ih hx
  rw [Nat.add_comm n k, pow_add, ← mul_assoc,
    mul_lt_iff_lt_one_left (hpow (Right.inv_pos.2 hb) n), inv_pow,
    mul_inv_lt_iff₀ (hpow hb k), one_mul]

/-- **Weight of a trace word.** In a linearly ordered semifield, let `0 ≤ c ≤ b ^ 2`,
`c ≤ A ^ 2 / m` and `0 ≤ b ≤ A * γ ^ 2` with `m > 0`. Then a word of length `L` with `e` distinct
edges, `2 * e ≤ L`, and `t` vertices, `1 ≤ t ≤ e + 1`, whose entries contribute
`c ^ e * b ^ (L - 2 * e)`, has weight at most `m * A ^ L * (γ ^ (2 * (L + 2 - 2 * t)) / m ^ t)`.
This is the form counted by the weighted Füredi–Komlós enumeration. -/
theorem pow_mul_pow_sub_le_mul_pow_div_pow {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] {b c A γ m : K} (hb : 0 ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b ^ 2)
    (hcA : c ≤ A ^ 2 / m) (hbA : b ≤ A * γ ^ 2) (hm : 0 < m) {e t L : ℕ} (ht : 1 ≤ t)
    (hte : t ≤ e + 1) (heL : 2 * e ≤ L) :
    c ^ e * b ^ (L - 2 * e) ≤ m * A ^ L * (γ ^ (2 * (L + 2 - 2 * t)) / m ^ t) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hexp : L + 2 - 2 * (t' + 1) = L - 2 * t' := by omega
  have hAL : A ^ L = (A ^ 2) ^ t' * A ^ (L - 2 * t') := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  calc _ ≤ c ^ t' * b ^ (L - 2 * t') := pow_mul_pow_sub_two_mul_le hb hc hcb (by omega) heL
    _ ≤ (A ^ 2 / m) ^ t' * (A * γ ^ 2) ^ (L - 2 * t') :=
        mul_le_mul (pow_le_pow_left₀ hc hcA _) (pow_le_pow_left₀ hb hbA _) (pow_nonneg hb _)
          (pow_nonneg (hc.trans hcA) _)
    _ = _ := by
        rw [hexp, hAL, div_pow, mul_pow, ← pow_mul γ 2]
        field_simp
        ring

/-- A nonzero element of a discrete archimedean ordered group with zero that admits `k`-th roots
for arbitrarily large `k : ℕ` is at least `1`. -/
private theorem one_le_of_forall_exists_le_pow_eq {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
    (hu : ∃ u : Γ, u < 1 ∧ ∀ δ < 1, δ ≤ u) {γ : Γ} (hγ : γ ≠ 0)
    (h : ∀ n : ℕ, ∃ k ≥ n, ∃ δ : Γ, δ ^ k = γ) :
    1 ≤ γ := by
  obtain ⟨u, hu1, hle⟩ := hu
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hu1 (Units.mk0 γ hγ)
  simp only [Units.val_mk0] at hn
  obtain ⟨k, hkn, δ, hδ⟩ := h n
  have hδ1 : δ < 1 := by
    by_contra! h1
    exact hlt.not_ge ((one_le_pow₀ h1).trans_eq hδ)
  have hpow : δ ^ k ≤ u ^ n :=
    (pow_le_pow_left (hle δ hδ1) k).trans (pow_le_pow_of_le_one zero_le hu1.le hkn)
  exact hn.not_ge (hδ ▸ hpow)

/-- **No nontrivial arbitrarily divisible values in a discrete archimedean ordered group with
zero.** In a `MulArchimedean` `LinearOrderedCommGroupWithZero Γ` admitting a largest element
strictly below `1`, if a nonzero `γ : Γ` is a `k`-th power for arbitrarily large `k : ℕ`, then
`γ = 1`. -/
theorem eq_one_of_forall_exists_le_pow_eq {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
    (hu : ∃ u : Γ, u < 1 ∧ ∀ δ < 1, δ ≤ u) {γ : Γ} (hγ : γ ≠ 0)
    (h : ∀ n : ℕ, ∃ k ≥ n, ∃ δ : Γ, δ ^ k = γ) :
    γ = 1 := by
  have hge := one_le_of_forall_exists_le_pow_eq hu hγ h
  have hge_inv : 1 ≤ γ⁻¹ :=
    one_le_of_forall_exists_le_pow_eq hu (inv_ne_zero hγ) fun n ↦ by
      obtain ⟨k, hkn, δ, hδ⟩ := h n
      exact ⟨k, hkn, δ⁻¹, by rw [inv_pow, hδ]⟩
  exact le_antisymm ((one_le_inv₀ (pos_iff_ne_zero.mpr hγ)).mp hge_inv) hge

end TauCeti
