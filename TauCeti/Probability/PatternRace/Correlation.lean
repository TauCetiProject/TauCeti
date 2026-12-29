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
public import Mathlib.Probability.UniformOn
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
* `TauCeti.Probability.PatternRace.correlation_append_singleton` and
  `TauCeti.Probability.PatternRace.one_add_correlation_eq_sum_range`: the correlation after one
  more letter, term by term. When `v` is not a suffix of `w` and every letter of `v` has
  positive probability, averaging the first over the law of the new letter gives the second,
  which is the fair-game step of the gamblers.
* `TauCeti.Probability.PatternRace.correlation_uniformOn_univ`: under the uniform law on a finite
  alphabet, the correlation is a natural number, given by a finite sum that can be evaluated.
* `TauCeti.Probability.PatternRace.correlation_uniformOn_bool_add_two_le`: for a fair coin,
  `correlation u v + 2 ≤ 2 ^ (v.length + 1)`.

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

open MeasureTheory ProbabilityTheory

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
  rw [chainPayoff_def, List.prod_inv, List.map_map, Function.comp_def]

/-- The chain payoff is nonnegative. -/
theorem chainPayoff_nonneg (μ : Measure α) (w : List α) : 0 ≤ chainPayoff μ w := by
  rw [chainPayoff_def]
  refine List.prod_nonneg fun x hx ↦ ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  exact inv_nonneg.2 measureReal_nonneg

/-- Under the uniform law on a finite alphabet `α`, the fair payoff of a word `w` is
`(Fintype.card α) ^ w.length`. -/
@[simp]
theorem chainPayoff_uniformOn_univ [Fintype α] [MeasurableSingletonClass α] (w : List α) :
    chainPayoff (uniformOn (Set.univ : Set α)) w = (Fintype.card α : ℝ) ^ w.length := by
  simp only [chainPayoff_def, measureReal_def, uniformOn_univ, Measure.count_singleton]
  rw [List.map_const', List.prod_replicate]
  simp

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
      if u.drop (u.length - k) = v.take k then chainPayoff μ (v.take k) else 0 := by
  simp only [correlation_def, List.rtake_eq_drop]

/-- Under the uniform law on a finite alphabet `α`, the correlation of `u` with `v` is the natural
number `∑ (Fintype.card α) ^ k`, over the lengths `1 ≤ k ≤ min u.length v.length` for which the
last `k` letters of `u` are the first `k` letters of `v`. For a fair coin this is twice Conway's
leading number. -/
theorem correlation_uniformOn_univ [Fintype α] [MeasurableSingletonClass α] (u v : List α) :
    correlation (uniformOn (Set.univ : Set α)) u v =
      ((∑ k ∈ Finset.Icc 1 (min u.length v.length),
        if u.rtake k = v.take k then Fintype.card α ^ k else 0 : ℕ) : ℝ) := by
  rw [correlation_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [chainPayoff_uniformOn_univ, List.length_take, min_eq_left (by omega), Nat.cast_ite,
    Nat.cast_pow, Nat.cast_zero]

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

/-- Lengthening the prefix `v.take j` of `v` by one letter adds to the correlation of `u` with it
the fair payoff of the longer prefix if that prefix is a suffix of `u`, and nothing otherwise. -/
theorem correlation_take_add_one (μ : Measure α) (u : List α) {v : List α} {j : ℕ}
    (hj : j < v.length) :
    correlation μ u (v.take (j + 1)) = correlation μ u (v.take j) +
      if v.take (j + 1) <:+ u then chainPayoff μ (v.take (j + 1)) else 0 := by
  simp only [correlation_def, List.length_take, List.take_take, min_eq_left hj.le,
    min_eq_left (Nat.succ_le_of_lt hj)]
  rcases le_or_gt u.length j with hu | hu
  · have hns : ¬ v.take (j + 1) <:+ u := fun h ↦ by
      have := h.length_le
      rw [List.length_take] at this
      omega
    rw [min_eq_left hu, min_eq_left (by omega)]
    simp only [hns, ite_false, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [min_eq_left (by omega : k ≤ j + 1), min_eq_left (by omega : k ≤ j)]
  · rw [min_eq_right (Nat.succ_le_of_lt hu), min_eq_right hu.le,
      Finset.sum_Icc_succ_top (by omega)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [min_eq_left (by omega : k ≤ j + 1), min_eq_left (by omega : k ≤ j)]
    · simp only [min_self, List.rtake_eq_drop, List.suffix_iff_eq_drop, List.length_take,
        min_eq_left (Nat.succ_le_of_lt hj), eq_comm]

/-- For a fair coin, the correlation of `u` with `v` is at most `2 + 4 + ⋯ + 2 ^ v.length`, the
sum of the fair payoffs of the nonempty prefixes of `v`. -/
theorem correlation_uniformOn_bool_add_two_le (u v : List Bool) :
    correlation (uniformOn Set.univ) u v + 2 ≤ 2 ^ (v.length + 1) := by
  suffices h : ∀ j ≤ v.length, correlation (uniformOn Set.univ) u (v.take j) + 2 ≤ 2 ^ (j + 1) by
    simpa using h v.length le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    rw [correlation_take_add_one _ u (by omega), chainPayoff_uniformOn_univ, List.length_take,
      min_eq_left hj, pow_succ _ (j + 1)]
    split_ifs
    · simp only [Fintype.card_bool, Nat.cast_ofNat]
      linarith
    · linarith [pow_pos (two_pos (α := ℝ)) (j + 1)]

/-- The correlation of `u` with a prefix of `v` grows with the length of the prefix. -/
theorem monotone_correlation_take (μ : Measure α) (u v : List α) :
    Monotone fun j ↦ correlation μ u (v.take j) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rcases lt_or_ge j v.length with hj | hj
  · rw [correlation_take_add_one μ u hj, le_add_iff_nonneg_right]
    split_ifs
    · exact chainPayoff_nonneg μ _
    · exact le_rfl
  · rw [List.take_of_length_le hj, List.take_of_length_le (by omega)]

/-- The correlation of `u` with `x :: v` is at most the fair payoff `(μ.real {x})⁻¹` of `x`
times `1 + correlation μ u v`. -/
theorem correlation_cons_right_le (μ : Measure α) (u v : List α) (x : α) :
    correlation μ u (x :: v) ≤ (μ.real {x})⁻¹ * (1 + correlation μ u v) := by
  have hx : 0 ≤ (μ.real {x})⁻¹ := inv_nonneg.2 measureReal_nonneg
  suffices h : ∀ j ≤ v.length,
      correlation μ u ((x :: v).take (j + 1)) ≤ (μ.real {x})⁻¹ * (1 + correlation μ u (v.take j)) by
    simpa using h v.length le_rfl
  intro j hj
  induction j with
  | zero =>
    rw [List.take_succ_cons, List.take_zero, correlation_singleton_right,
      correlation_nil_right, add_zero, mul_one]
    split_ifs
    · exact le_rfl
    · exact hx
  | succ j ih =>
    rw [correlation_take_add_one μ u (v := x :: v) (j := j + 1)
      (by rw [List.length_cons]; omega),
      correlation_take_add_one μ u (v := v) (j := j) (by omega), ← add_assoc, mul_add (b := 1 + _)]
    refine add_le_add (ih (by omega)) ?_
    rw [List.take_succ_cons, chainPayoff_cons]
    split_ifs with h h'
    · exact le_rfl
    · exact absurd ((List.suffix_cons x _).trans h) h'
    · exact mul_nonneg hx (chainPayoff_nonneg μ _)
    · rw [mul_zero]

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

/-- The correlation as a sum over `k < min u.length v.length` of the terms of length `k + 1`. -/
theorem correlation_eq_sum_range (μ : Measure α) (u v : List α) :
    correlation μ u v = ∑ k ∈ Finset.range (min u.length v.length),
      if u.rtake (k + 1) = v.take (k + 1) then chainPayoff μ (v.take (k + 1)) else 0 := by
  rw [correlation_def, Finset.range_eq_Ico, Finset.sum_Ico_add'
    (fun k ↦ if u.rtake k = v.take k then chainPayoff μ (v.take k) else 0) 0 _ 1, zero_add,
    Finset.Ico_add_one_right_eq_Icc]

/-- The correlation of `u` with `v` is at most the sum of the fair payoffs of the nonempty
prefixes of `v`. -/
theorem correlation_le_sum_chainPayoff_take (μ : Measure α) (u v : List α) :
    correlation μ u v ≤ ∑ k ∈ Finset.range v.length, chainPayoff μ (v.take (k + 1)) := by
  rw [correlation_eq_sum_range]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (min_le_right _ _)) fun k _ _ ↦ chainPayoff_nonneg μ _)
  split_ifs
  · exact le_rfl
  · exact chainPayoff_nonneg μ _

/-- The correlation of `w ++ [x]` with `v`: its term of length `k + 1` is present exactly when
the last `k` letters of `w` are the first `k` letters of `v` and `x` is the letter of `v` at
index `k`. -/
theorem correlation_append_singleton (μ : Measure α) (w v : List α) (x : α) :
    correlation μ (w ++ [x]) v = ∑ k ∈ Finset.range (min (w.length + 1) v.length),
      if w.rtake k = v.take k ∧ v[k]? = some x then chainPayoff μ (v.take (k + 1)) else 0 := by
  rw [correlation_eq_sum_range, List.length_append, List.length_singleton]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkv : k < v.length := by
    rw [Finset.mem_range] at hk
    omega
  simp only [List.rtake_concat_succ, List.take_add_one, List.getElem?_eq_getElem hkv,
    Option.toList_some, List.append_singleton_inj, Option.some_inj, eq_comm (a := x)]

/-- If `v` is not a suffix of `w`, then `1 + correlation μ w v` is the sum, over the lengths
`k < min (w.length + 1) v.length` for which the last `k` letters of `w` are the first `k` letters
of `v`, of the fair payoff of those letters. The term `k = 0` contributes the `1`. -/
theorem one_add_correlation_eq_sum_range (μ : Measure α) {w v : List α} (hvw : ¬ v <:+ w) :
    1 + correlation μ w v = ∑ k ∈ Finset.range (min (w.length + 1) v.length),
      if w.rtake k = v.take k then chainPayoff μ (v.take k) else 0 := by
  obtain ⟨L, hL⟩ : ∃ L, v.length = L + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦
    hvw (List.length_eq_zero_iff.1 h ▸ List.nil_suffix)
  rw [correlation_eq_sum_range]
  rcases le_or_gt v.length w.length with hle | hlt
  · have hlast : ¬ w.rtake (L + 1) = v.take (L + 1) := by
      rw [← hL, List.take_length]
      exact fun h ↦ hvw (h ▸ List.rtake_suffix w _)
    rw [min_eq_right (a := w.length + 1) (by omega), min_eq_right hle, hL, Finset.sum_range_succ,
      Finset.sum_range_succ']
    simp [hlast, add_comm]
  · rw [min_eq_left (a := w.length + 1) (by omega), min_eq_left hlt.le, Finset.sum_range_succ']
    simp [add_comm]

end TauCeti.Probability.PatternRace
