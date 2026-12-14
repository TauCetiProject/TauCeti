/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.SumFree.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Erdős's theorem on sum-free subsets

Every nonempty finite set `A` of nonzero integers has a sum-free subset `B` with
`#A + 1 ≤ 3 * #B`, that is, with more than `#A / 3` elements.

## Main results

* `TauCeti.card_image_natCast_Icc`: for `b < p`, the residues of `a, …, b` in `ZMod p` are
  `b + 1 - a` distinct elements.
* `TauCeti.isSumFree_image_natCast_Icc_of_lt`: the residues of `a, …, b` form a sum-free subset
  of `ZMod p` when `b < 2 * a` and `2 * b < p + a`.
* `TauCeti.isSumFree_image_natCast_Icc`: for `p = 3j + 2`, the residues of `j + 1, …, 2j + 1`
  form a sum-free subset of `ZMod p`.
* `TauCeti.exists_isSumFree_card_add_one_le`: Erdős's theorem, with the bound `(#A + 1) / 3` that
  Alon and Kleitman obtained from Erdős's argument.

## References

* S. Eberhard, B. Green and F. Manners, *Sets of integers with no large sum-free subset*,
  arXiv:1301.4579v3, §1, p. 1.
-/

public section

open Finset

namespace TauCeti

/-- For `b < p`, the residues of `a, …, b` in `ZMod p` are `b + 1 - a` distinct elements. -/
theorem card_image_natCast_Icc {p a b : ℕ} (hb : b < p) :
    #((Icc a b).image ((↑) : ℕ → ZMod p)) = b + 1 - a := by
  rw [card_image_of_injOn ((CharP.natCast_injOn_Iio (ZMod p) p).mono fun u hu ↦
    Set.mem_Iio.2 ((mem_Icc.1 (mem_coe.1 hu)).2.trans_lt hb)), Nat.card_Icc]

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

/-- For `p = 3j + 2`, the middle third of `ZMod p`, the residues of `j + 1, …, 2j + 1`, is a
sum-free set. -/
theorem isSumFree_image_natCast_Icc {p j : ℕ} (hpj : p = 3 * j + 2) :
    (((Icc (j + 1) (2 * j + 1)).image ((↑) : ℕ → ZMod p) : Finset (ZMod p)) :
      Set (ZMod p)).IsSumFree :=
  isSumFree_image_natCast_Icc_of_lt (by omega) (by omega)

/-- **Erdős's theorem on sum-free subsets**, with the bound of Alon and Kleitman: a nonempty
finite set `A` of nonzero integers has a sum-free subset `B` with `#A + 1 ≤ 3 * #B`. -/
theorem exists_isSumFree_card_add_one_le {A : Finset ℤ} (hA : A.Nonempty) (h0 : (0 : ℤ) ∉ A) :
    ∃ B ⊆ A, (B : Set ℤ).IsSumFree ∧ #A + 1 ≤ 3 * #B := by
  classical
  -- A prime `p = 3j + 2` larger than `|a|` for every `a ∈ A`.
  obtain ⟨p, hpA, hp, hp3⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 3) (a := 2) (by decide) (A.sup Int.natAbs)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hpj⟩ : ∃ j, p = 3 * j + 2 :=
    ⟨p / 3, by have := (ZMod.natCast_eq_natCast_iff' p 2 3).mp (by simpa using hp3); omega⟩
  set M : Finset (ZMod p) := (Icc (j + 1) (2 * j + 1)).image (↑) with hM_def
  have hM : #M = j + 1 := by
    rw [hM_def, card_image_natCast_Icc (by omega)]
    omega
  have hMsf : (M : Set (ZMod p)).IsSumFree := by
    rw [hM_def]
    exact isSumFree_image_natCast_Icc hpj
  -- Every `a ∈ A` is nonzero modulo `p`, so the `t` with `t * a ∈ M` are as many as the elements
  -- of `M`.
  have hcount (a : ℤ) (ha : a ∈ A) : #{t : ZMod p | t * (a : ZMod p) ∈ M} = j + 1 := by
    have ha0 : (a : ZMod p) ≠ 0 := fun h ↦ h0 <| by
      rwa [← Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
        (by simpa using (le_sup ha).trans_lt hpA)]
    rw [← hM]
    exact card_equiv (Equiv.mulRight₀ _ ha0) fun t ↦ by simp
  -- Counting the pairs `(t, a)` with `t * a ∈ M` in two ways, some `t` takes at least the
  -- average number `#A * (j + 1) / p` of elements of `A` into `M`.
  have hsum : ∑ t : ZMod p, #{a ∈ A | t * ((a : ℤ) : ZMod p) ∈ M} = #A * (j + 1) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := A)
      (r := fun (t : ZMod p) (a : ℤ) ↦ t * (a : ZMod p) ∈ M)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this, sum_const_nat hcount]
  obtain ⟨t, -, ht⟩ := exists_le_of_sum_le univ_nonempty (f := fun _ ↦ #A * (j + 1))
    (g := fun t ↦ p * #{a ∈ A | t * ((a : ℤ) : ZMod p) ∈ M}) (by
      simp [← mul_sum, hsum])
  refine ⟨{a ∈ A | t * ((a : ℤ) : ZMod p) ∈ M}, filter_subset _ _,
    Set.isSumFree_iff.mpr fun x hx y hy hxy ↦ ?_, ?_⟩
  · -- Multiplication by `t` takes a solution of `x + y = z` in the subset into `M`.
    rw [mem_coe, mem_filter] at hx hy hxy
    exact hMsf.add_notMem (mem_coe.2 hx.2) (mem_coe.2 hy.2)
      (mem_coe.2 (by rw [Int.cast_add, mul_add] at hxy; exact hxy.2))
  · refine le_of_not_gt fun hlt ↦ ?_
    have h1 := Nat.mul_le_mul_left 3 ht
    have h2 := Nat.mul_le_mul_left p (Nat.le_of_lt_succ hlt)
    subst hpj
    nlinarith [hA.card_pos]

end TauCeti
