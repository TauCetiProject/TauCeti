/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.DropRight
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import TauCeti.Data.List.DropRight

/-!
# Correlations of words with letter weights

Letters of an alphabet `α` are drawn with law `μ`, and words are lists `List α`. The fair payoff
of a chain of bets on a word `w` is `chainPayoff μ w`, the product of the reciprocal letter
probabilities `(μ.real {a})⁻¹` over the letters of `w` (with Lean's convention `0⁻¹ = 0`). It
equals `1 / P(w)` for the probability `P(w)` of the word.

The correlation `correlation μ u v` of a word `u` with a word `v` is the sum, over the lengths
`1 ≤ k ≤ min u.length v.length` for which the last `k` letters of `u` are the first `k` letters of
`v`, of `chainPayoff μ (v.take k)`. It is the money held at the end of `u` by a team of gamblers
who bet at fair odds on the successive letters of `v`, one gambler starting at each draw. It is
not symmetric, and it vanishes when `u` or `v` is empty. These correlations express the winning
probabilities and the mean length of a race between patterns of letters drawn independently with
law `μ`.

## Main definitions

* `TauCeti.Probability.PatternRace.chainPayoff`: the fair payoff of a chain of bets on a word.
* `TauCeti.Probability.PatternRace.correlation`: the correlation of two words.

## Main statements

* `TauCeti.Probability.PatternRace.correlation_eq_of_isSuffix`: if `u` is a suffix of `s`, and
  either `v` is not longer than `u` or `u` is not a factor of `v`, then
  `correlation μ s v = correlation μ u v`.

## References

* J. B. Miller, *Penney's game odds from no-arbitrage*, arXiv:1904.09888v3 (31 May 2026),
  https://arxiv.org/abs/1904.09888v3, Section 3, eqs. (3)-(5) (the correlation `R_A(B)` with
  general letter probabilities).
* D. H. Kang, *A martingale approach to the study of occurrence of sequence patterns in repeated
  experiments*, notes for MATH 833, University of Wisconsin-Madison, Fall 2012,
  https://people.math.wisc.edu/~roch/teaching_files/833.f12/DaeHanKang.pdf, Definition 2.2 and
  (2.3) (the correlation `A * B`).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Probability.PatternRace

variable {α : Type*} [MeasurableSpace α]

/-- The fair payoff of a chain of bets on the word `w`: the product over the letters `a` of `w`
of the reciprocal letter probabilities `(μ.real {a})⁻¹` (with Lean's convention `0⁻¹ = 0`). -/
def chainPayoff (μ : Measure α) (w : List α) : ℝ :=
  (w.map fun a ↦ (μ.real {a})⁻¹).prod

/-- Unfolding lemma for `chainPayoff`. -/
theorem chainPayoff_def (μ : Measure α) (w : List α) :
    chainPayoff μ w = (w.map fun a ↦ (μ.real {a})⁻¹).prod :=
  (rfl)

/-- The chain payoff of the empty word is `1`. -/
@[simp]
theorem chainPayoff_nil (μ : Measure α) : chainPayoff μ [] = 1 := by
  rw [chainPayoff_def, List.map_nil, List.prod_nil]

/-- The chain payoff of `a :: w` is `(μ.real {a})⁻¹` times the chain payoff of `w`. -/
@[simp]
theorem chainPayoff_cons (μ : Measure α) (a : α) (w : List α) :
    chainPayoff μ (a :: w) = (μ.real {a})⁻¹ * chainPayoff μ w := by
  rw [chainPayoff_def, chainPayoff_def, List.map_cons, List.prod_cons]

/-- The chain payoff of a one-letter word `[a]` is `(μ.real {a})⁻¹`. -/
theorem chainPayoff_singleton (μ : Measure α) (a : α) : chainPayoff μ [a] = (μ.real {a})⁻¹ := by
  rw [chainPayoff_cons, chainPayoff_nil, mul_one]

/-- The chain payoff of a concatenation is the product of the chain payoffs. -/
@[simp]
theorem chainPayoff_append (μ : Measure α) (w w' : List α) :
    chainPayoff μ (w ++ w') = chainPayoff μ w * chainPayoff μ w' := by
  rw [chainPayoff_def, chainPayoff_def, chainPayoff_def, List.map_append, List.prod_append]

/-- The chain payoff of `w` is the reciprocal of the probability `Π_{a ∈ w} μ.real {a}` of `w`. -/
theorem chainPayoff_eq_inv_prod (μ : Measure α) (w : List α) :
    chainPayoff μ w = ((w.map fun a ↦ μ.real {a}).prod)⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih => rw [chainPayoff_cons, ih, List.map_cons, List.prod_cons, mul_inv]

/-- The chain payoff is nonnegative. -/
theorem chainPayoff_nonneg (μ : Measure α) (w : List α) : 0 ≤ chainPayoff μ w := by
  rw [chainPayoff_def]
  refine List.prod_nonneg fun x hx ↦ ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  exact inv_nonneg.2 measureReal_nonneg

variable [DecidableEq α]

/-- The correlation of the word `u` with the word `v`: the sum, over the lengths
`1 ≤ k ≤ min u.length v.length` for which the last `k` letters of `u` are the first `k` letters of
`v`, of the fair payoff `chainPayoff μ (v.take k)` of those letters. -/
def correlation (μ : Measure α) (u v : List α) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (min u.length v.length),
    if u.rtake k = v.take k then chainPayoff μ (v.take k) else 0

/-- Unfolding lemma for `correlation`. -/
theorem correlation_def (μ : Measure α) (u v : List α) :
    correlation μ u v = ∑ k ∈ Finset.Icc 1 (min u.length v.length),
      if u.rtake k = v.take k then chainPayoff μ (v.take k) else 0 :=
  (rfl)

/-- The correlation written with `u.drop (u.length - k)`, the last `k` letters of `u`. -/
theorem correlation_eq_sum_drop (μ : Measure α) (u v : List α) :
    correlation μ u v = ∑ k ∈ Finset.Icc 1 (min u.length v.length),
      if u.drop (u.length - k) = v.take k then chainPayoff μ (v.take k) else 0 :=
  (rfl)

/-- The correlation of the empty word with any word is `0`. -/
@[simp]
theorem correlation_nil_left (μ : Measure α) (v : List α) : correlation μ [] v = 0 := by
  simp [correlation_def]

/-- The correlation of any word with the empty word is `0`. -/
@[simp]
theorem correlation_nil_right (μ : Measure α) (u : List α) : correlation μ u [] = 0 := by
  simp [correlation_def]

/-- The correlation of a one-letter word `[a]` with `v` is `(μ.real {a})⁻¹` if `v` starts with
`a`, and `0` otherwise. -/
theorem correlation_singleton_left (μ : Measure α) (a : α) (v : List α) :
    correlation μ [a] v = if v.head? = some a then (μ.real {a})⁻¹ else 0 := by
  cases v with
  | nil => simp
  | cons b v =>
    obtain rfl | hab := eq_or_ne b a
    · simp [correlation_eq_sum_drop]
    · simp [correlation_eq_sum_drop, hab, hab.symm]

/-- The correlation of `u` with a one-letter word `[b]` is `(μ.real {b})⁻¹` if `u` ends with
`b`, and `0` otherwise. -/
theorem correlation_singleton_right (μ : Measure α) (u : List α) (b : α) :
    correlation μ u [b] = if u.getLast? = some b then (μ.real {b})⁻¹ else 0 := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u x _ =>
    obtain rfl | hxb := eq_or_ne x b
    · simp [correlation_def, List.rtake_eq_reverse_take_reverse]
    · simp [correlation_def, List.rtake_eq_reverse_take_reverse, hxb]

/-- The correlation is nonnegative. -/
theorem correlation_nonneg (μ : Measure α) (u v : List α) : 0 ≤ correlation μ u v := by
  rw [correlation_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact chainPayoff_nonneg μ _
  · exact le_rfl

/-- If `u` is a suffix of `s` and either `v` is not longer than `u` or `u` is not a factor of `v`,
then `s` and `u` have the same correlation with `v`. -/
theorem correlation_eq_of_isSuffix (μ : Measure α) {u s v : List α}
    (hus : u <:+ s) (hv : v.length ≤ u.length ∨ ¬ u <:+: v) :
    correlation μ s v = correlation μ u v := by
  have hus_len := hus.length_le
  rw [correlation_def, correlation_def, ← Finset.sum_subset
    (Finset.Icc_subset_Icc_right (min_le_min_right v.length hus_len))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hus.rtake_eq (by omega)]
  · intro k hk hk'
    rw [Finset.mem_Icc] at hk hk'
    have hku : u.length < k := by omega
    refine ite_eq_right fun heq ↦ ?_
    rcases hv with hv | hv
    · omega
    · -- The last `k` letters of `s` end with `u`, and they are the first `k` letters of `v`.
      have hsuf : u <:+ s.rtake k :=
        List.suffix_of_suffix_length_le hus (List.rtake_suffix _ _)
          (by rw [List.length_rtake]; omega)
      rw [heq] at hsuf
      exact hv (hsuf.isInfix.trans (List.take_prefix k v).isInfix)

end TauCeti.Probability.PatternRace
