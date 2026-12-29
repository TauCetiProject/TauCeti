/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.GroupTheory.Divisible
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Order.CountableDenseLinearOrder
import TauCeti.Algebra.Order.Monoid.Unbundled.Pow
import TauCeti.Order.Compare

/-!
# Divisible ordered abelian groups

An ordered abelian group, written multiplicatively, in which every element has an `n`-th root for
every `n ≠ 0` is densely ordered. If it is also nontrivial, then finitely many inequalities
`g * c ^ k ≤ 1` in one unknown `c` can be solved as soon as they can be solved in some other ordered
abelian group in which the coefficients `g` satisfy the same inequalities.

## Main results

* `TauCeti.denselyOrdered_of_isRootableBy`: a divisible ordered abelian group is densely ordered.
* `TauCeti.mul_zpow_le_one_iff_of_pos` and `TauCeti.mul_zpow_le_one_iff_of_neg`: in any ordered
  abelian group, `x * b ^ k ≤ 1` is equivalent to a bound of `b ^ (k * m)` by `x ^ (-m)`, from
  above for `m > 0` and from below for `m < 0`.
* `TauCeti.exists_forall_mul_zpow_le_one_iff_mul_zpow_le_one`: let `p : G →* M` and `q : G →* N`
  be homomorphisms to ordered abelian groups with `p g ≤ 1 ↔ q g ≤ 1` for all `g`, and let `N` be
  nontrivial and divisible. For every `b : M` and every finite set of pairs `(g, k)` there is
  `c : N` with `p g * b ^ k ≤ 1 ↔ q g * c ^ k ≤ 1` for all of these pairs.

`TauCeti.exists_forall_mul_zpow_le_one_iff_mul_zpow_le_one` is the algebraic content of the
elimination of one quantifier in the theory of nontrivial divisible ordered abelian groups (Marker,
*Model Theory: An Introduction*, §3.1).
-/

public section

namespace TauCeti

/-- An ordered abelian group in which every element has an `n`-th root for every `n ≠ 0` is densely
ordered. -/
@[to_additive /-- An ordered abelian group in which every element is divisible by every `n ≠ 0` is
densely ordered. -/]
theorem denselyOrdered_of_isRootableBy (Γ : Type*) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] [IsRootableBy Γ ℕ] : DenselyOrdered Γ where
  dense a b hab := by
    obtain ⟨m, hm⟩ := IsRootableBy.exists_root (a * b) (two_ne_zero (α := ℕ))
    exact ⟨m, mem_Ioo_of_sq_eq_mul hab hm⟩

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
  rw [mul_zpow_le_one_iff_of_pos x b k (neg_pos.2 hm), mul_neg, zpow_neg, zpow_neg x (-m),
    inv_le_inv_iff]

/-- **Solving finitely many inequalities in one unknown.** Let `p : G →* M` and `q : G →* N` be
homomorphisms to ordered abelian groups that send the same elements of `G` below `1`, where `N` is
nontrivial and divisible. For every `b : M` and every finite set of pairs `(g, k)`, some `c : N`
satisfies exactly those inequalities `q g * c ^ k ≤ 1` whose counterparts `p g * b ^ k ≤ 1` hold. -/
@[to_additive /-- **Solving finitely many inequalities in one unknown.** Let `p : G →+ M` and
`q : G →+ N` be homomorphisms to ordered abelian groups that send the same elements of `G` below
`0`, where `N` is nontrivial and divisible. For every `b : M` and every finite set of pairs
`(g, k)`, some `c : N` satisfies exactly those inequalities `q g + k • c ≤ 0` whose counterparts
`p g + k • b ≤ 0` hold. -/]
theorem exists_forall_mul_zpow_le_one_iff_mul_zpow_le_one {G M N : Type*} [Group G]
    [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
    [CommGroup N] [LinearOrder N] [IsOrderedMonoid N] [Nontrivial N] [IsRootableBy N ℕ]
    {p : G →* M} {q : G →* N} (hpq : ∀ g, p g ≤ 1 ↔ q g ≤ 1) (S : Finset (G × ℤ)) (b : M) :
    ∃ c : N, ∀ s ∈ S, p s.1 * b ^ s.2 ≤ 1 ↔ q s.1 * c ^ s.2 ≤ 1 := by
  classical
  have := denselyOrdered_of_isRootableBy N
  -- A common multiple `n` of the nonzero exponents.
  let n : ℕ := ∏ s ∈ S with s.2 ≠ 0, s.2.natAbs
  have hn : 0 < n := Finset.prod_pos fun s hs => Int.natAbs_pos.2 (Finset.mem_filter.1 hs).2
  have hdvd (s) (hs : s ∈ S) (h0 : s.2 ≠ 0) : (n : ℤ) = s.2 * (n / s.2) :=
    (Int.mul_ediv_cancel' (Int.natAbs_dvd_natAbs.1 (Finset.dvd_prod_of_mem
      (fun s : G × ℤ => s.2.natAbs) (Finset.mem_filter.2 ⟨hs, h0⟩)))).symm
  -- The values of `p` and `q` at the cut points `s.1 ^ (-(n / s.2))` are ordered in the same way.
  let cut : G × ℤ → G := fun s => s.1 ^ (-((n : ℤ) / s.2))
  have hle (g h : G) : p g ≤ p h ↔ q g ≤ q h := by
    simpa only [map_mul, map_inv, mul_inv_le_one_iff_le] using hpq (g * h⁻¹)
  let f : Order.PartialIso M N := ⟨S.image fun s => (p (cut s), q (cut s)), by
    simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ s - rfl _ t - rfl
    exact cmp_eq_cmp_of_le_iff_le (hle _ _) (hle _ _)⟩
  -- So some `γ` lies in the cut of `N` corresponding to that of `b ^ n`; take an `n`-th root.
  obtain ⟨γ, hγ⟩ := f.exists_across (b ^ n)
  obtain ⟨c, rfl⟩ := IsRootableBy.exists_root γ hn.ne'
  refine ⟨c, fun s hs => ?_⟩
  by_cases h0 : s.2 = 0
  · simpa [h0] using hpq s.1
  have hcut := hγ _ (Finset.mem_image_of_mem _ hs)
  -- Raise both inequalities to the power `n / s.2`, whose sign decides the side of the cut.
  have hn' := hdvd s hs h0
  have hm : (n : ℤ) / s.2 ≠ 0 := right_ne_zero_of_mul (hn' ▸ Int.natCast_ne_zero.2 hn.ne')
  rw [← zpow_natCast b, ← zpow_natCast c, hn'] at hcut
  rcases hm.lt_or_gt with hm | hm
  · rw [mul_zpow_le_one_iff_of_neg _ b _ hm, mul_zpow_le_one_iff_of_neg _ c _ hm,
      ← map_zpow, ← map_zpow]
    exact le_iff_le_of_cmp_eq_cmp hcut
  · rw [mul_zpow_le_one_iff_of_pos _ b _ hm, mul_zpow_le_one_iff_of_pos _ c _ hm,
      ← map_zpow, ← map_zpow]
    exact le_iff_le_of_cmp_eq_cmp (cmp_eq_cmp_symm.1 hcut)

end TauCeti
