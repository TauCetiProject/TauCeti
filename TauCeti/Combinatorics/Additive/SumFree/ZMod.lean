/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.SumFree.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic

/-!
# Sum-free sets of residues

This file bounds sum-free sets of residues from both sides. Residues of suitable intervals are
sum-free, which gives large sum-free sets in `ZMod p` and, through prime quotients, in every
finite abelian group. Conversely, for a prime `p` the Cauchy–Davenport theorem
(`ZMod.cauchy_davenport`) shows that no sum-free subset of `ZMod p` has more than `(p + 1) / 3`
elements, since `A + A` has at least `2 * #A - 1` elements and is disjoint from `A`.

## Main results

* `TauCeti.isSumFree_image_natCast_Icc_of_lt`: the residues of `a, …, b` form a sum-free subset
  of `ZMod p` when `b < 2 * a` and `2 * b < p + a`.
* `Set.IsSumFree.three_mul_card_le_add_one`: a sum-free subset `A` of `ZMod p`, for a prime `p`,
  has `3 * #A ≤ p + 1`.
-/

public section

open Finset
open scoped Pointwise

namespace TauCeti

/-- The residues of `a, …, b` form a sum-free subset of `ZMod p` when `b < 2 * a` and
`2 * b < p + a`. -/
theorem isSumFree_image_natCast_Icc_of_lt {p a b : ℕ} (hba : b < 2 * a) (hb : 2 * b < p + a) :
    (((Icc a b).image ((↑) : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p)).IsSumFree := by
  refine Set.isSumFree_iff.mpr fun x hx y hy hxy ↦ ?_
  simp only [coe_image, coe_Icc, Set.mem_image, Set.mem_Icc] at hx hy hxy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨w, hw, hwuv⟩ := hxy
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega)] at hwuv
  -- The sum `u + v` lies in `{2a, …, 2b}`; reduced modulo `p` it is either itself, above `b`,
  -- or `u + v - p ≤ 2b - p`, below `a`.
  rcases lt_or_ge (u + v) p with h | h
  · rw [Nat.mod_eq_of_lt h] at hwuv
    omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hwuv
    omega

end TauCeti

namespace Set.IsSumFree

/-- A sum-free subset `A` of `ZMod p`, for a prime `p`, has `3 * #A ≤ p + 1`, that is, at most
`(p + 1) / 3` elements. Primality is needed: `{1, 3}` is a sum-free subset of `ZMod 4`. -/
theorem three_mul_card_le_add_one {p : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)}
    (hA : (A : Set (ZMod p)).IsSumFree) : 3 * #A ≤ p + 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  -- The sumset `A + A` lies outside `A`, so `#(A + A) + #A ≤ p`.
  have hdisj : Disjoint (A + A) A := Finset.disjoint_left.2 fun x hx hxA ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    exact hA.add_notMem ha hb hxA
  have hcard : #(A + A) + #A ≤ p := by
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_univ _).trans_eq (ZMod.card p)
  have hcd := ZMod.cauchy_davenport hp.out hne hne
  have := hne.card_pos
  omega

end Set.IsSumFree

