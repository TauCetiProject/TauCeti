/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Completing prescribed pairs in a perfect matching

Specify disjoint pairs by a perfect matching on their set of endpoints. Counting the
completions on the remaining points gives the probability of seeing all those pairs in
a uniformly random perfect matching. The power bound is convenient for union bounds
over many choices of pairs in the configuration model.
-/

public section

open Finset
open scoped Nat

namespace TauCeti.PerfectMatching

variable {α : Type*} [Fintype α] [DecidableEq α] {s : Finset α}

/-- Matchings containing the prescribed pairs are equinumerous with matchings
on the remaining points, even when both sets of matchings are empty. -/
theorem card_filter_extending (P : PerfectMatching s) :
    #{D : PerfectMatching α | ∀ x : s, D.val x = P.val x} =
      Fintype.card (PerfectMatching {x : α // x ∉ s}) := by
  let e := Equiv.sumCompl (· ∈ s)
  let join (Q : PerfectMatching {x : α // x ∉ s}) : PerfectMatching (s ⊕ {x : α // x ∉ s}) :=
    .mk (Equiv.Perm.sumCongr P.val Q.val)
      (by rintro (a | b) <;> simp)
      (by rintro (a | b) <;> simp [apply_ne])
  have left (Q) (x : s) : (congr e (join Q)).val x = P.val x := by
    simp [e, join]
  have right (Q) (x : {x : α // x ∉ s}) : (congr e (join Q)).val x = Q.val x := by
    simp [e, join]
  rw [← Fintype.card_subtype]
  symm
  apply Fintype.card_of_bijective (f := fun Q ↦ ⟨congr e (join Q), left Q⟩)
  constructor
  · intro Q R h
    apply PerfectMatching.ext
    intro x
    have hx := congrArg (fun D : PerfectMatching α ↦ D.val x) (congrArg Subtype.val h)
    exact Subtype.ext (by simpa only [right] using hx)
  · rintro ⟨D, hD⟩
    have h (x : s) : (congr e.symm D).val (.inl x) = .inl (P.val x) := by
      simp [e, hD]
    obtain ⟨Q, hQ⟩ := exists_val_eq_sumCongr _ h
    refine ⟨Q, Subtype.ext ?_⟩
    rw [← Equiv.eq_symm_apply, congr_symm]
    exact PerfectMatching.ext fun x ↦ by simp [join, hQ]

/-- Multiplying the completion count by the successive numbers of possible partners
recovers the size of the full sample space. -/
theorem card_filter_extending_mul_prod (P : PerfectMatching s) {m : ℕ} (hs : #s = 2 * m) :
    #{D : PerfectMatching α | ∀ x : s, D.val x = P.val x} *
      (∏ i ∈ range m, (Fintype.card α - 2 * i - 1)) = Fintype.card (PerfectMatching α) := by
  by_cases he : Even (Fintype.card α)
  swap
  · let := isEmpty_perfectMatching_of_not_even he
    simp
  obtain ⟨n, hn⟩ := he
  rw [← two_mul] at hn
  have hmn : m ≤ n := by have := card_le_univ s; omega
  have hc : Fintype.card {x : α // x ∉ s} = 2 * (n - m) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hs, hn, Nat.mul_sub]
  rw [card_filter_extending, card_perfectMatching _ hc, card_perfectMatching _ hn, hn]
  clear hs hc P
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← ih (by omega), mul_comm _ (2 * n - 2 * m - 1), ← mul_assoc]
    congr 1
    rw [show 2 * (n - m) - 1 = (2 * n - 2 * m - 2) + 1 by omega,
      Nat.doubleFactorial_add_one, mul_comm]
    congr 2 <;> omega

/-- Under the uniform law on perfect matchings, the probability of containing the
prescribed pairs is the reciprocal of a descending product of odd numbers. -/
theorem prob_extending_eq (P : PerfectMatching s) {m : ℕ} (hs : #s = 2 * m)
    (he : Even (Fintype.card α)) :
    (#{D : PerfectMatching α | ∀ x : s, D.val x = P.val x} : ℝ) /
      Fintype.card (PerfectMatching α) =
      1 / (∏ i ∈ range m, (Fintype.card α - 2 * i - 1 : ℕ) : ℕ) := by
  have h := card_filter_extending_mul_prod P hs
  have hpos : 0 < Fintype.card (PerfectMatching α) := by
    obtain ⟨n, hn⟩ := he
    rw [card_perfectMatching α (hn.trans (two_mul n).symm)]
    exact Nat.doubleFactorial_pos _
  rw [← h] at hpos ⊢
  have ha := left_ne_zero_of_mul (ne_of_gt hpos)
  rw [Nat.cast_mul, div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr ha)]

/-- If some points remain, each factor in the denominator exceeds the number
of remaining points, giving a uniform power bound. On odd-sized types the ratio
is zero by convention and there is no uniform law. -/
theorem prob_extending_le (P : PerfectMatching s) {m : ℕ} (hs : #s = 2 * m)
    (hlt : 2 * m < Fintype.card α) :
    (#{D : PerfectMatching α | ∀ x : s, D.val x = P.val x} : ℝ) /
      Fintype.card (PerfectMatching α) ≤ 1 / (↑(Fintype.card α - 2 * m) : ℝ) ^ m := by
  by_cases he : Even (Fintype.card α)
  · rw [prob_extending_eq P hs he]
    apply one_div_le_one_div_of_le (by have := Nat.sub_pos_of_lt hlt; positivity)
    rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    calc
      _ = ∏ _i ∈ range m, (Fintype.card α - 2 * m) := by simp
      _ ≤ _ := prod_le_prod₀ (by simp) fun i hi ↦ by have := mem_range.mp hi; omega
  · let := isEmpty_perfectMatching_of_not_even he
    rw [Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    positivity

end TauCeti.PerfectMatching
