/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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

variable {α : Type*} {p : α → Prop} [DecidablePred p]

private def completeMatching (P : PerfectMatching {x // p x})
    (Q : PerfectMatching {x // ¬ p x}) :
    {D : PerfectMatching α // ∀ x : {x // p x}, D.val x = P.val x} :=
  ⟨congr (Equiv.sumCompl p) (P.sumCongr Q), by intro x; simp⟩

private theorem completeMatching_bijective (P : PerfectMatching {x // p x}) :
    Function.Bijective (completeMatching P) := by
  let e := Equiv.sumCompl p
  constructor
  · intro Q R h
    simp only [completeMatching, Subtype.mk.injEq] at h
    have he := (congr e).injective h
    exact (sumCongr_inj.mp he).2
  · rintro ⟨D, hD⟩
    have h (x : {x // p x}) : (congr e.symm D).val (.inl x) = .inl (P.val x) := by
      simp [e, hD]
    obtain ⟨Q, hQ⟩ := exists_val_eq_sumCongr _ h
    refine ⟨Q, Subtype.ext ?_⟩
    rw [completeMatching, ← Equiv.eq_symm_apply, congr_symm]
    exact Subtype.ext (by rw [sumCongr_val, hQ])

/-- Completing the prescribed pairs of `P` amounts to choosing a perfect matching
on the remaining points. The inverse joins the two matchings. -/
noncomputable def extendingEquiv (P : PerfectMatching {x // p x}) :
    {D : PerfectMatching α // ∀ x : {x // p x}, D.val x = P.val x} ≃
      PerfectMatching {x : α // ¬ p x} :=
  (Equiv.ofBijective (completeMatching P) (completeMatching_bijective P)).symm

/-- The inverse transports the sum of the prescribed and remaining matchings. -/
theorem extendingEquiv_symm_apply_val (P : PerfectMatching {x // p x})
    (Q : PerfectMatching {x // ¬ p x}) :
    ((extendingEquiv P).symm Q).val = congr (Equiv.sumCompl p) (P.sumCongr Q) := by
  rw [extendingEquiv, Equiv.symm_symm, Equiv.ofBijective_apply, completeMatching]

/-- On prescribed points the completed matching agrees with `P`. -/
@[simp]
theorem extendingEquiv_symm_apply_val_of_pos (P : PerfectMatching {x // p x})
    (Q : PerfectMatching {x : α // ¬ p x}) (x : {x // p x}) :
    ((extendingEquiv P).symm Q).val.val x = P.val x :=
  ((extendingEquiv P).symm Q).property x

/-- On remaining points the completed matching agrees with `Q`. -/
@[simp]
theorem extendingEquiv_symm_apply_val_of_neg (P : PerfectMatching {x // p x})
    (Q : PerfectMatching {x : α // ¬ p x}) (x : {x : α // ¬ p x}) :
    ((extendingEquiv P).symm Q).val.val x = Q.val x := by
  rw [extendingEquiv_symm_apply_val]
  simp

/-- Restricting a completion preserves the partners of the remaining points. -/
@[simp]
theorem extendingEquiv_apply_val (P : PerfectMatching {x // p x})
    (D : {D : PerfectMatching α // ∀ x : {x // p x}, D.val x = P.val x})
    (x : {x : α // ¬ p x}) :
    ((extendingEquiv P D).val x : α) = D.val.val x := by
  simpa only [Equiv.symm_apply_apply] using
    (extendingEquiv_symm_apply_val_of_neg P (extendingEquiv P D) x).symm

variable [DecidableEq α] {s : Finset α} [Fintype α]

/-- Matchings containing the prescribed pairs are equinumerous with matchings
on the remaining points, even when both sets of matchings are empty. -/
theorem card_filter_extending (P : PerfectMatching s) :
    #{D : PerfectMatching α | ∀ x : s, D.val x = P.val x} =
      Fintype.card (PerfectMatching {x : α // x ∉ s}) := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (extendingEquiv (p := (· ∈ s)) P)

private lemma odd_doubleFactorial_mul_prod {m n : ℕ} (hmn : m ≤ n) :
    (2 * (n - m) - 1)‼ * (∏ i ∈ range m, (2 * n - 2 * i - 1)) = (2 * n - 1)‼ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : (2 * (n - m) - 1)‼ =
        (2 * n - 2 * m - 1) * (2 * (n - (m + 1)) - 1)‼ := by
      rw [show 2 * (n - m) - 1 = 2 * (n - (m + 1)) + 1 by omega,
        Nat.doubleFactorial_add_one, show 2 * (n - (m + 1)) + 1 = 2 * n - 2 * m - 1 by omega]
    rw [prod_range_succ, ← ih (by omega), step]
    ac_rfl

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
  exact odd_doubleFactorial_mul_prod hmn

/-- Under the uniform law on perfect matchings, the probability of containing the
prescribed pairs is the reciprocal of a descending product of odd numbers. -/
theorem card_filter_extending_div_card_eq (P : PerfectMatching s) {m : ℕ} (hs : #s = 2 * m)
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
theorem card_filter_extending_div_card_le (P : PerfectMatching s) {m : ℕ} (hs : #s = 2 * m)
    (hlt : 2 * m < Fintype.card α) :
    (#{D : PerfectMatching α | ∀ x : s, D.val x = P.val x} : ℝ) /
      Fintype.card (PerfectMatching α) ≤ 1 / (↑(Fintype.card α - 2 * m) : ℝ) ^ m := by
  by_cases he : Even (Fintype.card α)
  · rw [card_filter_extending_div_card_eq P hs he]
    apply one_div_le_one_div_of_le (by have := Nat.sub_pos_of_lt hlt; positivity)
    rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    simpa only [card_range] using pow_card_le_prod (range m)
      (fun i ↦ Fintype.card α - 2 * i - 1) (Fintype.card α - 2 * m)
      (fun i hi ↦ by have := mem_range.mp hi; omega)
  · let := isEmpty_perfectMatching_of_not_even he
    rw [Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    positivity

end TauCeti.PerfectMatching
