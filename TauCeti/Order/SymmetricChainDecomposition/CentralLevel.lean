/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SymmetricChainDecomposition.ProductOfChains
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Order.Grade.RankGenFun

/-!
# The proportion of the middle level in a product of chains

Let `t : ι → ℕ` and `N = ∑ i, t i`. The product of chains `(i : ι) → Fin (t i + 1)` has
`∏ i, (t i + 1)` elements, and the Boolean lattice of the same total rank `N` has `2 ^ N`. We show
that the middle level `{x | ∑ i, x i = N / 2}` takes up at most as large a proportion of the product
of chains as the middle level takes up of the Boolean lattice:

`#{x | ∑ i, x i = N / 2} * 2 ^ N ≤ (∏ i, (t i + 1)) * N.choose (N / 2)`.

In probabilistic terms, a sum of independent uniform variables on `{0, …, t i}` is at most as likely
to take its central value as a binomial variable with parameters `N` and `1 / 2`. The comparison is
special to the middle level: the bottom level of a chain `Fin 3` has proportion `1 / 3`, but the
bottom level of the Boolean lattice of rank `2` has proportion `1 / 4`.

The proof splits a chain with `a + 2` elements into chains with `a + 1` and with `2` elements. By
symmetry and unimodality of the rank numbers of the remaining factors, each splitting can only
increase the proportion of the middle level.

## Main results

* `TauCeti.card_filter_sum_eq_half_mul_two_pow_le_piFin`: the inequality above.

## References

* J. Eddy, E. Fuchs, M. Litman, D. Martin, N. Tripeny, *Connectivity of Markoff mod-p graphs and
  maximal divisors*, author revision of 29 July 2024, Lemma 3.19 (the case of the lattice of
  divisors of a number).
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The rank-generating function `1 + X + ⋯ + X ^ a` of a chain with `a + 1` elements. -/
private noncomputable def chainPoly (a : ℕ) : ℕ[X] := ∑ j ∈ range (a + 1), X ^ j

/-- The rank-generating function of a product of chains, with `s` the multiset of their ranks. -/
private noncomputable def chainsPoly (s : Multiset ℕ) : ℕ[X] := (s.map chainPoly).prod

private theorem chainsPoly_cons (a : ℕ) (s : Multiset ℕ) :
    chainsPoly (a ::ₘ s) = chainPoly a * chainsPoly s := by
  simp [chainsPoly]

private theorem chainPoly_zero : chainPoly 0 = 1 := by simp [chainPoly]

private theorem chainPoly_one : chainPoly 1 = 1 + X := by simp [chainPoly, sum_range_succ]

/-- The coefficients of `chainsPoly` are the rank numbers of a product of chains. -/
private theorem coeff_chainsPoly_map {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ℕ) (k : ℕ) :
    (chainsPoly (univ.val.map t)).coeff k =
      #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = k} := by
  have h : chainsPoly (univ.val.map t) = rankGenFun ℕ ((i : ι) → Fin (t i + 1)) := by
    simp [chainsPoly, chainPoly, Multiset.map_map]
  rw [h, coeff_rankGenFun]
  simp only [grade_piFin, Nat.cast_id]

/-- Every multiset of ranks is the family of ranks of a product of chains over some `Fin n`. -/
private theorem exists_eq_map_univ (s : Multiset ℕ) :
    ∃ (n : ℕ) (t : Fin n → ℕ), s = univ.val.map t := by
  induction s using Quotient.inductionOn with
  | h l => exact ⟨l.length, l.get, by simp [Fin.univ_val_map]⟩

private theorem sum_map_univ {ι : Type*} [Fintype ι] (t : ι → ℕ) :
    (univ.val.map t).sum = ∑ i, t i := (rfl)

/-- There is nothing above the top level. -/
private theorem coeff_chainsPoly_eq_zero {s : Multiset ℕ} {k : ℕ} (h : s.sum < k) :
    (chainsPoly s).coeff k = 0 := by
  obtain ⟨n, t, rfl⟩ := exists_eq_map_univ s
  rw [coeff_chainsPoly_map, card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  exact not_le.2 h (hx ▸ grade_piFin x ▸ grade_piFin_le x)

/-- The coefficients of `chainsPoly s` are symmetric about `s.sum / 2` and decrease away from it. -/
private theorem coeff_chainsPoly_le {s : Multiset ℕ} {i j : ℕ}
    (h : |(2 * j - s.sum : ℤ)| ≤ |(2 * i - s.sum : ℤ)|) :
    (chainsPoly s).coeff i ≤ (chainsPoly s).coeff j := by
  obtain hi | hi := lt_or_ge s.sum i
  · exact coeff_chainsPoly_eq_zero hi ▸ Nat.zero_le _
  have hj : min i (s.sum - i) ≤ min j (s.sum - j) ∧ j ≤ s.sum := by
    rcases abs_cases (2 * j - s.sum : ℤ) with h₁ | h₁ <;>
      rcases abs_cases (2 * i - s.sum : ℤ) with h₂ | h₂ <;> omega
  -- Reflect both levels into the lower half, where the rank numbers increase.
  have key (k : ℕ) (hk : k ≤ s.sum) :
      (chainsPoly s).coeff (min k (s.sum - k)) = (chainsPoly s).coeff k := by
    obtain hk' | hk' := min_choice k (s.sum - k) <;> rw [hk']
    obtain ⟨n, t, rfl⟩ := exists_eq_map_univ s
    simpa only [coeff_chainsPoly_map, sum_map_univ] using card_filter_sum_eq_sub_piFin hk
  rw [← key i hi, ← key j hj.2]
  have hle (k : ℕ) : min k (s.sum - k) ≤ s.sum / 2 := by omega
  have hi' := hle i
  have hj' := hle j
  obtain ⟨n, t, rfl⟩ := exists_eq_map_univ s
  simpa only [coeff_chainsPoly_map] using
    monotoneOn_card_filter_sum_eq_piFin (t := t) hi' hj' hj.1

/-- Among the levels `m, m - 1, …, m - (a + 1)` of a product of chains, with `m` the middle level
after multiplying by a chain of rank `a + 1`, the two outer ones are together at most twice as large
as any inner one. -/
private theorem coeff_add_coeff_mul_X_pow_le (s : Multiset ℕ) {a j : ℕ} (hj : j < a) :
    (chainsPoly s).coeff ((s.sum + (a + 1)) / 2) +
        (chainsPoly s * X ^ (a + 1)).coeff ((s.sum + (a + 1)) / 2) ≤
      2 * (chainsPoly s * X ^ (j + 1)).coeff ((s.sum + (a + 1)) / 2) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (s.sum + (a + 1)) / 2 := ⟨_, rfl⟩
  rw [← hm]
  simp only [coeff_mul_X_pow']
  by_cases hjm : j + 1 ≤ m
  · have h₀ : (chainsPoly s).coeff m ≤ (chainsPoly s).coeff (m - (j + 1)) := by
      refine coeff_chainsPoly_le ?_
      rcases abs_cases (2 * m - s.sum : ℤ) with h₁ | h₁ <;>
        rcases abs_cases (2 * (m - (j + 1) : ℕ) - s.sum : ℤ) with h₂ | h₂ <;> omega
    have h₁ : (if a + 1 ≤ m then (chainsPoly s).coeff (m - (a + 1)) else 0) ≤
        (chainsPoly s).coeff (m - (j + 1)) := by
      split_ifs with ham
      · refine coeff_chainsPoly_le ?_
        rcases abs_cases (2 * (m - (a + 1) : ℕ) - s.sum : ℤ) with h₁ | h₁ <;>
          rcases abs_cases (2 * (m - (j + 1) : ℕ) - s.sum : ℤ) with h₂ | h₂ <;> omega
      · exact Nat.zero_le _
    rw [ite_eq_left hjm]
    omega
  · rw [coeff_chainsPoly_eq_zero (by omega), ite_eq_right (by omega), zero_add]
    exact Nat.zero_le _

/-- **Splitting one chain.** Replacing a chain of rank `a + 1` in a product of chains by a chain of
rank `a` and a chain of rank `1` does not decrease the proportion of the middle level. -/
private theorem coeff_mul_chainPoly_succ_le (s : Multiset ℕ) (a : ℕ) :
    2 * (a + 1) * (chainsPoly s * chainPoly (a + 1)).coeff ((s.sum + (a + 1)) / 2) ≤
      (a + 2) * (chainsPoly s * (chainPoly 1 * chainPoly a)).coeff ((s.sum + (a + 1)) / 2) := by
  set m := (s.sum + (a + 1)) / 2
  -- The inner levels are counted by `S`, the outer ones by the other two summands.
  set S := ∑ j ∈ range a, (chainsPoly s * X ^ (j + 1)).coeff m with hS
  have h₁ : (chainsPoly s * chainPoly (a + 1)).coeff m =
      S + (chainsPoly s * X ^ (a + 1)).coeff m + (chainsPoly s).coeff m := by
    rw [chainPoly, sum_range_succ', sum_range_succ]
    simp only [mul_add, mul_sum, coeff_add, finsetSum_coeff, pow_zero, mul_one, hS]
  have h₂ : (chainsPoly s * (chainPoly 1 * chainPoly a)).coeff m =
      (chainsPoly s * chainPoly (a + 1)).coeff m + S := by
    have : chainPoly 1 * chainPoly a = chainPoly (a + 1) + ∑ j ∈ range a, X ^ (j + 1) := by
      rw [chainPoly_one, add_mul, one_mul]
      simp only [chainPoly, mul_sum, ← pow_succ']
      rw [sum_range_succ (fun j ↦ (X : ℕ[X]) ^ (j + 1)) a, sum_range_succ _ (a + 1)]
      ring
    rw [this, mul_add, coeff_add, mul_sum, finsetSum_coeff]
  have h₃ : a * ((chainsPoly s).coeff m + (chainsPoly s * X ^ (a + 1)).coeff m) ≤ 2 * S := by
    rw [hS, mul_sum]
    simpa using card_nsmul_le_sum (range a) _ _ fun j hj ↦
      coeff_add_coeff_mul_X_pow_le s (mem_range.1 hj)
  rw [h₂, h₁]
  linarith

/-- Replacing one chain of rank `a` by `a` chains of rank `1` does not decrease the proportion of
the middle level. -/
private theorem coeff_mul_chainPoly_mul_two_pow_le (a : ℕ) (s : Multiset ℕ) :
    (chainsPoly s * chainPoly a).coeff ((s.sum + a) / 2) * 2 ^ a ≤
      (a + 1) * (chainsPoly s * chainPoly 1 ^ a).coeff ((s.sum + a) / 2) := by
  induction a generalizing s with
  | zero => simp [chainPoly_zero]
  | succ a ih =>
    have h := ih (1 ::ₘ s)
    rw [chainsPoly_cons, Multiset.sum_cons, show 1 + s.sum + a = s.sum + (a + 1) by ring,
      show chainPoly 1 * chainsPoly s * chainPoly a =
        chainsPoly s * (chainPoly 1 * chainPoly a) by ring,
      show chainPoly 1 * chainsPoly s * chainPoly 1 ^ a =
        chainsPoly s * chainPoly 1 ^ (a + 1) by ring] at h
    refine le_of_mul_le_mul_left ?_ a.succ_pos
    calc (a + 1) * ((chainsPoly s * chainPoly (a + 1)).coeff ((s.sum + (a + 1)) / 2) * 2 ^ (a + 1))
        = 2 * (a + 1) * (chainsPoly s * chainPoly (a + 1)).coeff ((s.sum + (a + 1)) / 2) *
            2 ^ a := by ring
      _ ≤ (a + 2) * (chainsPoly s * (chainPoly 1 * chainPoly a)).coeff ((s.sum + (a + 1)) / 2) *
            2 ^ a := Nat.mul_le_mul_right _ (coeff_mul_chainPoly_succ_le s a)
      _ = (a + 2) * ((chainsPoly s * (chainPoly 1 * chainPoly a)).coeff ((s.sum + (a + 1)) / 2) *
            2 ^ a) := by ring
      _ ≤ (a + 2) * ((a + 1) *
            (chainsPoly s * chainPoly 1 ^ (a + 1)).coeff ((s.sum + (a + 1)) / 2)) :=
          Nat.mul_le_mul_left _ h
      _ = (a + 1) * ((a + 1 + 1) *
            (chainsPoly s * chainPoly 1 ^ (a + 1)).coeff ((s.sum + (a + 1)) / 2)) := by ring

/-- Replacing the chains with ranks in `u` by `u.sum` chains of rank `1` does not decrease the
proportion of the middle level. -/
private theorem coeff_mul_chainsPoly_mul_two_pow_le (u s : Multiset ℕ) :
    (chainsPoly s * chainsPoly u).coeff ((s.sum + u.sum) / 2) * 2 ^ u.sum ≤
      (u.map (· + 1)).prod * (chainsPoly s * chainPoly 1 ^ u.sum).coeff ((s.sum + u.sum) / 2) := by
  induction u using Multiset.induction_on generalizing s with
  | empty => simp [chainsPoly]
  | cons a u ih =>
    -- First replace the chains of `u`, then the chain of rank `a`.
    have h₁ := ih (a ::ₘ s)
    have h₂ := coeff_mul_chainPoly_mul_two_pow_le a (Multiset.replicate u.sum 1 + s)
    have hrep : chainsPoly (Multiset.replicate u.sum 1 + s) =
        chainPoly 1 ^ u.sum * chainsPoly s := by
      simp [chainsPoly]
    rw [chainsPoly_cons, Multiset.sum_cons, show a + s.sum + u.sum = s.sum + (a + u.sum) by ring,
      show chainPoly a * chainsPoly s * chainsPoly u =
        chainsPoly s * (chainPoly a * chainsPoly u) by ring] at h₁
    rw [hrep, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
      show u.sum + s.sum + a = s.sum + (a + u.sum) by ring,
      show chainPoly 1 ^ u.sum * chainsPoly s * chainPoly a =
        chainPoly a * chainsPoly s * chainPoly 1 ^ u.sum by ring,
      show chainPoly 1 ^ u.sum * chainsPoly s * chainPoly 1 ^ a =
        chainsPoly s * chainPoly 1 ^ (a + u.sum) by ring] at h₂
    rw [chainsPoly_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons]
    set m := (s.sum + (a + u.sum)) / 2
    calc (chainsPoly s * (chainPoly a * chainsPoly u)).coeff m * 2 ^ (a + u.sum)
        = (chainsPoly s * (chainPoly a * chainsPoly u)).coeff m * 2 ^ u.sum * 2 ^ a := by ring
      _ ≤ (u.map (· + 1)).prod * (chainPoly a * chainsPoly s * chainPoly 1 ^ u.sum).coeff m *
            2 ^ a := Nat.mul_le_mul_right _ h₁
      _ = (u.map (· + 1)).prod *
            ((chainPoly a * chainsPoly s * chainPoly 1 ^ u.sum).coeff m * 2 ^ a) := by ring
      _ ≤ (u.map (· + 1)).prod *
            ((a + 1) * (chainsPoly s * chainPoly 1 ^ (a + u.sum)).coeff m) :=
          Nat.mul_le_mul_left _ h₂
      _ = (a + 1) * (u.map (· + 1)).prod *
            (chainsPoly s * chainPoly 1 ^ (a + u.sum)).coeff m := by ring

/-- **The middle level of a product of chains has at most the proportion of the middle level of the
Boolean lattice of the same total rank.** With `N = ∑ i, t i`, the middle level of
`(i : ι) → Fin (t i + 1)` satisfies
`#{x | ∑ i, x i = N / 2} / ∏ i, (t i + 1) ≤ N.choose (N / 2) / 2 ^ N`, stated here without
denominators. -/
theorem card_filter_sum_eq_half_mul_two_pow_le_piFin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℕ) :
    #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = (∑ i, t i) / 2} * 2 ^ (∑ i, t i) ≤
      (∏ i, (t i + 1)) * (∑ i, t i).choose ((∑ i, t i) / 2) := by
  have h := coeff_mul_chainsPoly_mul_two_pow_le (univ.val.map t) 0
  have hprod : ((univ.val.map t).map (· + 1)).prod = ∏ i, (t i + 1) := by
    rw [Multiset.map_map]
    rfl
  have hempty : chainsPoly 0 = 1 := by simp [chainsPoly]
  rwa [hempty, one_mul, one_mul, Multiset.sum_zero, zero_add, sum_map_univ, hprod,
    coeff_chainsPoly_map, chainPoly_one, coeff_one_add_X_pow, Nat.cast_id] at h

end TauCeti
