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

/-!
# Divisible ordered abelian groups

An ordered abelian group, written multiplicatively, in which every element has an `n`-th root for
every `n ≠ 0` is densely ordered. If it is also nontrivial, then finitely many inequalities
`g * c ^ k ≤ 1` in one unknown `c` can be solved as soon as they can be solved in some other ordered
abelian group in which the coefficients `g` satisfy the same inequalities.

## Main results

* `TauCeti.denselyOrdered_of_isRootableBy`: a divisible ordered abelian group is densely ordered.
* `TauCeti.exists_forall_mul_zpow_le_one_iff`: let `p : G →* M` and `q : G →* N` be homomorphisms
  to ordered abelian groups with `p g ≤ 1 ↔ q g ≤ 1` for all `g`, and let `N` be nontrivial and
  divisible. For every `b : M` and every finite set of pairs `(g, k)` there is `c : N` with
  `p g * b ^ k ≤ 1 ↔ q g * c ^ k ≤ 1` for all of these pairs.

The second result is the algebraic content of the elimination of one quantifier in the theory of
nontrivial divisible ordered abelian groups (Marker, *Model Theory: An Introduction*, §3.1).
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
    -- For a square root `y` of `b / a`, the element `a * y` lies strictly between `a` and `b`.
    obtain ⟨y, hy⟩ := IsRootableBy.exists_root (b / a) (two_ne_zero (α := ℕ))
    have hy1 : 1 < y := (one_lt_pow_iff two_ne_zero).1 (hy ▸ one_lt_div'.2 hab)
    refine ⟨a * y, lt_mul_of_one_lt_right' a hy1, ?_⟩
    rw [← lt_div_iff_mul_lt', ← hy, pow_two]
    exact lt_mul_of_one_lt_right' y hy1

/-- Clearing the exponent of the unknown: if `n = k * m > 0`, then the inequality `x * b ^ k ≤ 1`
bounds `b ^ n` by `x ^ (-m)`, from above when `k > 0` and from below when `k < 0`. -/
@[to_additive]
private theorem mul_zpow_le_one_iff {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (x b : Γ) {n : ℕ} {k m : ℤ} (hn : 0 < n) (h : (n : ℤ) = k * m) :
    (x * b ^ k ≤ 1 ↔ if 0 < k then b ^ n ≤ x ^ (-m) else x ^ (-m) ≤ b ^ n) := by
  have hkm : 0 < k * m := h ▸ Int.natCast_pos.2 hn
  have hb : b ^ n = (b ^ k) ^ m := by rw [← zpow_natCast, h, zpow_mul]
  have hx : x ^ (-m) = (x⁻¹) ^ m := by rw [zpow_neg, inv_zpow]
  rw [hb, hx, mul_comm, ← le_inv_iff_mul_le_one_right]
  split_ifs with hk
  · exact (zpow_le_zpow_iff_left ((pos_iff_pos_of_mul_pos hkm).1 hk)).symm
  · have hm : 0 < -m := neg_pos.2 ((neg_iff_neg_of_mul_pos hkm).1
      (lt_of_le_of_ne (not_lt.1 hk) (left_ne_zero_of_mul hkm.ne')))
    rw [← zpow_le_zpow_iff_left hm, zpow_neg, zpow_neg, inv_le_inv_iff]

/-- **Solving finitely many inequalities in one unknown.** Let `p : G →* M` and `q : G →* N` be
homomorphisms to ordered abelian groups that send the same elements of `G` below `1`, where `N` is
nontrivial and divisible. For every `b : M` and every finite set of pairs `(g, k)`, some `c : N`
satisfies exactly those inequalities `q g * c ^ k ≤ 1` whose counterparts `p g * b ^ k ≤ 1` hold. -/
@[to_additive /-- **Solving finitely many inequalities in one unknown.** Let `p : G →+ M` and
`q : G →+ N` be homomorphisms to ordered abelian groups that send the same elements of `G` below
`0`, where `N` is nontrivial and divisible. For every `b : M` and every finite set of pairs
`(g, k)`, some `c : N` satisfies exactly those inequalities `q g + k • c ≤ 0` whose counterparts
`p g + k • b ≤ 0` hold. -/]
theorem exists_forall_mul_zpow_le_one_iff {G M N : Type*} [Group G]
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
    simp only [cmp, cmpUsing, ← not_le, hle]⟩
  -- So some `γ` lies in the cut of `N` corresponding to that of `b ^ n`; take an `n`-th root.
  obtain ⟨γ, hγ⟩ := f.exists_across (b ^ n)
  obtain ⟨c, rfl⟩ := IsRootableBy.exists_root γ hn.ne'
  refine ⟨c, fun s hs => ?_⟩
  by_cases h0 : s.2 = 0
  · simpa [h0] using hpq s.1
  have hcut := hγ _ (Finset.mem_image_of_mem _ hs)
  rw [mul_zpow_le_one_iff _ b hn (hdvd s hs h0), mul_zpow_le_one_iff _ c hn (hdvd s hs h0),
    ← map_zpow, ← map_zpow]
  split_ifs
  · exact le_iff_le_of_cmp_eq_cmp (cmp_eq_cmp_symm.1 hcut)
  · exact le_iff_le_of_cmp_eq_cmp hcut

end TauCeti
