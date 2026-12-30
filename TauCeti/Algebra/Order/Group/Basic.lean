/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Compare
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Finset.Max

/-!
# Integer powers in ordered abelian groups

This file complements `Mathlib.Algebra.Order.Group.Basic`. In an ordered abelian group, written
multiplicatively, an inequality `x * b ^ k ≤ 1` can be raised to a nonzero integer power `m`. This
turns finitely many inequalities in one unknown `b` into bounds for a single power of `b`.

## Main results

* `TauCeti.mul_zpow_le_one_iff_of_pos` and `TauCeti.mul_zpow_le_one_iff_of_neg`: in any ordered
  abelian group, `x * b ^ k ≤ 1` is equivalent to a bound of `b ^ (k * m)` by `x ^ (-m)`, from
  above for `m > 0` and from below for `m < 0`.
* `TauCeti.mul_zpow_le_one_iff_of_cmp_zpow_eq`: if `k ∣ n` for a nonzero integer `n`, matching
  comparisons of `x ^ (-(n / k))` with `b ^ n` and `y ^ (-(n / k))` with `c ^ n` imply
  `x * b ^ k ≤ 1 ↔ y * c ^ k ≤ 1`.
* `TauCeti.exists_mul_pow_lt_of_finset`: in a nontrivial ordered group, every coset `b * Γ ^ L`
  (`L > 0`) contains an element strictly below any finite set `S`.
-/

public section

namespace TauCeti

/-- Raising the inequality `x * b ^ k ≤ 1` to a positive power `m` gives an upper bound for
`b ^ (k * m)`. -/
@[to_additive /-- Multiplying the inequality `x + k • b ≤ 0` by a positive integer `m` gives
an upper bound for `(k * m) • b`. -/]
theorem mul_zpow_le_one_iff_of_pos {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (x b : Γ) (k : ℤ) {m : ℤ} (hm : 0 < m) : x * b ^ k ≤ 1 ↔ b ^ (k * m) ≤ x ^ (-m) := by
  rw [zpow_mul, zpow_neg, ← inv_zpow, zpow_le_zpow_iff_left hm, mul_comm,
    le_inv_iff_mul_le_one_right]

/-- Raising the inequality `x * b ^ k ≤ 1` to a negative power `m` gives a lower bound for
`b ^ (k * m)`. -/
@[to_additive /-- Multiplying the inequality `x + k • b ≤ 0` by a negative integer `m` gives
a lower bound for `(k * m) • b`. -/]
theorem mul_zpow_le_one_iff_of_neg {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (x b : Γ) (k : ℤ) {m : ℤ} (hm : m < 0) : x * b ^ k ≤ 1 ↔ x ^ (-m) ≤ b ^ (k * m) := by
  rw [mul_zpow_le_one_iff_of_pos x b k (neg_pos.2 hm), Int.mul_neg, zpow_neg, zpow_neg x (-m),
    inv_le_inv_iff]

/-- If `k ∣ n` for a nonzero integer `n`, and the cut point `x ^ (-(n / k))` compares to `b ^ n`
in the same way as `y ^ (-(n / k))` compares to `c ^ n`, then `x * b ^ k ≤ 1 ↔ y * c ^ k ≤ 1`. -/
@[to_additive /-- If `k ∣ n` for a nonzero integer `n`, and the cut point `-(n / k) • x` compares
to `n • b` in the same way as `-(n / k) • y` compares to `n • c`, then
`x + k • b ≤ 0 ↔ y + k • c ≤ 0`. -/]
theorem mul_zpow_le_one_iff_of_cmp_zpow_eq {M N : Type*}
    [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
    [CommGroup N] [LinearOrder N] [IsOrderedMonoid N]
    {x b : M} {y c : N} {k n : ℤ} (hn : n ≠ 0) (hk : k ∣ n)
    (hcmp : cmp (x ^ (-(n / k))) (b ^ n) = cmp (y ^ (-(n / k))) (c ^ n)) :
    x * b ^ k ≤ 1 ↔ y * c ^ k ≤ 1 := by
  have hmul : k * (n / k) = n := Int.mul_ediv_cancel' hk
  have hm : n / k ≠ 0 := fun h => hn (by simpa [h] using hmul.symm)
  rw [show b ^ n = b ^ (k * (n / k)) by rw [hmul],
    show c ^ n = c ^ (k * (n / k)) by rw [hmul]] at hcmp
  rcases hm.lt_or_gt with hm | hm
  · rw [mul_zpow_le_one_iff_of_neg x b k hm, mul_zpow_le_one_iff_of_neg y c k hm]
    exact le_iff_le_of_cmp_eq_cmp hcmp
  · rw [mul_zpow_le_one_iff_of_pos x b k hm, mul_zpow_le_one_iff_of_pos y c k hm]
    exact le_iff_le_of_cmp_eq_cmp (cmp_eq_cmp_symm.1 hcmp)

/-- In a nontrivial ordered group, for any element `b`, positive exponent `L`, and finite set `S`,
there exists `η` such that `b * η ^ L < s` for every `s ∈ S`. -/
@[to_additive /-- In a nontrivial ordered additive group, for any element `b`, positive
coefficient `L`, and finite set `S`, there exists `η` such that `b + L • η < s` for every
`s ∈ S`. -/]
theorem exists_mul_pow_lt_of_finset {Γ : Type*} [Group Γ] [LinearOrder Γ] [MulLeftMono Γ]
    [Nontrivial Γ] (b : Γ) {L : ℕ} (hL : 0 < L) (S : Finset Γ) :
    ∃ η : Γ, ∀ s ∈ S, b * η ^ L < s := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, by simp⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have ⟨a, ha⟩ : ∃ a : Γ, 1 < a :=
    hg.lt_or_gt.elim (fun h => ⟨g⁻¹, one_lt_inv.2 h⟩) (fun h => ⟨g, h⟩)
  let smin : Γ := S.min' hSne
  let z : Γ := min 1 (b⁻¹ * smin)
  let η : Γ := z * a⁻¹
  have hη_le : η ≤ 1 :=
    (mul_le_of_le_one_right' (inv_le_one.2 ha.le)).trans (min_le_left _ _)
  have hηL : η ^ L < z := calc
    η ^ L ≤ η ^ 1 := pow_le_pow_right_of_le_one hη_le hL
    _ = z * a⁻¹ := pow_one _
    _ < z := mul_lt_of_lt_one_right' z (inv_lt_one.2 ha)
  refine ⟨η, fun s hs => ?_⟩
  have hlt_min : b * η ^ L < smin := calc
    b * η ^ L < b * z := mul_lt_mul_right hηL b
    _ ≤ b * (b⁻¹ * smin) := mul_le_mul_right (min_le_right _ _) b
    _ = smin := mul_inv_cancel_left b smin
  exact hlt_min.trans_le (S.min'_le s hs)

end TauCeti
