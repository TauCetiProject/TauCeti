/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Lattice.Submodular
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Greedy maximization of a monotone submodular set function

Let `f` be a monotone submodular function on the finite subsets of a type, and let
`s 0, s 1, ..., s l` be a sequence of finite sets in which each `s (i + 1)` is `s i` with one
element added, chosen so that the value of `f` after the addition is as large as possible. Then
for every finite set `T` with at most `k` elements outside `s 0`,
`f T - f (s l) ≤ (1 - 1 / k) ^ l * (f T - f (s 0))`. For a greedy sequence that starts at the
empty set, after `k` steps the gap `f T - f (s k)` is at most `1 / e` times the gap
`f T - f ∅`, for every set `T` with at most `k` elements.

The proof bounds one step at a time: monotonicity and the marginal bound
`TauCeti.IsSubmodular.sub_le_sum_insert_sub` show that the increase of `f` at a greedy step is at
least the fraction `1 / k` of the remaining gap to `f T`.

## Main declarations

* `TauCeti.IsSubmodular.sub_le_pow_mul_sub_of_greedy`: the bound of Nemhauser, Wolsey and Fisher,
  with the factor `(1 - 1 / k) ^ l`.
* `TauCeti.IsSubmodular.sub_le_exp_mul_sub_of_greedy`: the same bound with the factor
  `Real.exp (-l / k)`.
* `TauCeti.IsSubmodular.one_sub_exp_neg_one_mul_le_of_greedy`: for `0 ≤ f (s 0)` and `l = k`,
  the greedy set has at least the fraction `1 - 1 / e` of the value of every set with at most `k`
  elements outside `s 0`.

## References

* G. L. Nemhauser, L. A. Wolsey and M. L. Fisher, *An analysis of approximations for maximizing
  submodular set functions I*, Mathematical Programming 14 (1978), 265-294.
* A. Krause and D. Golovin, *Submodular function maximization*, Theorem 1.5.
* F. Bach, *Learning with submodular functions: a convex optimization perspective*,
  Proposition 11.1.
-/

public section

namespace TauCeti

namespace IsSubmodular

variable {α K : Type*} [DecidableEq α]

section Field

variable [Field K] [PartialOrder K] [IsOrderedRing K] [PosMulReflectLT K]

/-- One greedy step: if `insert x S` has the greatest value of `f` among the sets `insert y S`,
then the gap `f T - f (insert x S)` is at most `1 - 1 / k` times the gap `f T - f S`, for every
set `T` with at most `k` elements outside `S`. -/
private theorem sub_le_one_sub_one_div_mul_sub {f : Finset α → K} (hf : IsSubmodular f)
    (hmono : Monotone f) {S T : Finset α} {k : ℕ} (hT : (T \ S).card ≤ k) {x : α}
    (hx : ∀ y, f (insert y S) ≤ f (insert x S)) :
    f T - f (insert x S) ≤ (1 - 1 / (k : K)) * (f T - f S) := by
  have hΔ : 0 ≤ f (insert x S) - f S := sub_nonneg.mpr (hmono (Finset.subset_insert x S))
  have hk : f T - f S ≤ k * (f (insert x S) - f S) :=
    calc f T - f S ≤ f (S ∪ T) - f S := sub_le_sub_right (hmono Finset.subset_union_right) _
      _ ≤ ∑ y ∈ T \ S, (f (insert y S) - f S) := hf.sub_le_sum_insert_sub S T
      _ ≤ (T \ S).card • (f (insert x S) - f S) :=
        Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ sub_le_sub_right (hx y) _
      _ = ((T \ S).card : K) * (f (insert x S) - f S) := nsmul_eq_mul _ _
      _ ≤ k * (f (insert x S) - f S) := by gcongr
  have hdiv : 1 / (k : K) * (f T - f S) ≤ f (insert x S) - f S := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simpa using hΔ
    · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (by exact_mod_cast hpos)]
      exact hk
  calc f T - f (insert x S) = (f T - f S) - (f (insert x S) - f S) := by abel
    _ ≤ (f T - f S) - 1 / (k : K) * (f T - f S) := sub_le_sub_left hdiv _
    _ = (1 - 1 / (k : K)) * (f T - f S) := by rw [sub_mul, one_mul]

/-- The bound of Nemhauser, Wolsey and Fisher for greedy maximization. Let `f` be a monotone
submodular set function and let `s 0, ..., s l` be a sequence of finite sets in which each
`s (i + 1)` is `insert x (s i)` for an `x` that gives the greatest value of `f` among the sets
`insert y (s i)`. Then for every finite set `T` with at most `k` elements outside `s 0`,
`f T - f (s l) ≤ (1 - 1 / k) ^ l * (f T - f (s 0))`. For `k = 0` the factor is `1`, because
division by zero gives zero. -/
theorem sub_le_pow_mul_sub_of_greedy {f : Finset α → K} (hf : IsSubmodular f)
    (hmono : Monotone f) (s : ℕ → Finset α) (l : ℕ)
    (hs : ∀ i < l, ∃ x, s (i + 1) = insert x (s i) ∧
      ∀ y, f (insert y (s i)) ≤ f (insert x (s i)))
    {k : ℕ} {T : Finset α} (hT : (T \ s 0).card ≤ k) :
    f T - f (s l) ≤ (1 - 1 / (k : K)) ^ l * (f T - f (s 0)) := by
  have hk : 0 ≤ 1 - 1 / (k : K) := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · rw [sub_nonneg, one_div]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hpos)
  induction l generalizing s with
  | zero => simp
  | succ l ih =>
    obtain ⟨x, hsx, hx⟩ := hs 0 l.succ_pos
    rw [zero_add] at hsx
    have hstep := sub_le_one_sub_one_div_mul_sub hf hmono hT hx
    rw [← hsx] at hstep
    have hT' : (T \ s 1).card ≤ k := (Finset.card_le_card (Finset.sdiff_subset_sdiff
      subset_rfl (hsx ▸ Finset.subset_insert x (s 0)))).trans hT
    rw [pow_succ, mul_assoc]
    exact (ih (fun i ↦ s (i + 1)) (fun i hi ↦ hs (i + 1) (by omega)) hT').trans <|
      mul_le_mul_of_nonneg_left hstep (pow_nonneg hk l)

end Field

/-- The bound of Nemhauser, Wolsey and Fisher with an exponential factor. Let `f` be a monotone
submodular real set function and let `s 0, ..., s l` be built by adding at each step an element that
gives the greatest value of `f`. Then for every finite set `T` with at most `k` elements outside
`s 0`, `f T - f (s l) ≤ Real.exp (-l / k) * (f T - f (s 0))`. -/
theorem sub_le_exp_mul_sub_of_greedy {f : Finset α → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (s : ℕ → Finset α) (l : ℕ)
    (hs : ∀ i < l, ∃ x, s (i + 1) = insert x (s i) ∧
      ∀ y, f (insert y (s i)) ≤ f (insert x (s i)))
    {k : ℕ} {T : Finset α} (hT : (T \ s 0).card ≤ k) :
    f T - f (s l) ≤ Real.exp (-l / k) * (f T - f (s 0)) := by
  rcases le_total 0 (f T - f (s 0)) with h | h
  · have hpow : (1 - 1 / (k : ℝ)) ^ l ≤ Real.exp (-l / k) := by
      rw [show -(l : ℝ) / k = l * -(1 / k) by ring, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Nat.one_sub_one_div_cast_nonneg k) (Real.one_sub_le_exp_neg _) l
    exact (hf.sub_le_pow_mul_sub_of_greedy hmono s l hs hT).trans <|
      mul_le_mul_of_nonneg_right hpow h
  · have hl : f (s 0) ≤ f (s l) := by
      have h0 := hf.sub_le_pow_mul_sub_of_greedy hmono s l hs (k := 0) (T := ∅) (by simp)
      simp only [Nat.cast_zero, div_zero, sub_zero, one_pow, one_mul] at h0
      linarith
    have hexp : Real.exp (-l / k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) k.cast_nonneg)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hexp) h]

/-- The approximation ratio `1 - 1 / e` of greedy maximization. Let `f` be a monotone submodular
real set function, and let `s 0, ..., s k` be built by adding at each step an element that gives
the greatest value of `f`, with `0 ≤ f (s 0)`. Then `(1 - Real.exp (-1)) * f T ≤ f (s k)` for
every finite set `T` with at most `k` elements outside `s 0`. -/
theorem one_sub_exp_neg_one_mul_le_of_greedy {f : Finset α → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (s : ℕ → Finset α) (k : ℕ) (h₀ : 0 ≤ f (s 0))
    (hs : ∀ i < k, ∃ x, s (i + 1) = insert x (s i) ∧
      ∀ y, f (insert y (s i)) ≤ f (insert x (s i)))
    {T : Finset α} (hT : (T \ s 0).card ≤ k) :
    (1 - Real.exp (-1)) * f T ≤ f (s k) := by
  have hexp := Real.exp_pos (-1)
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have hTs : f T ≤ f (s 0) :=
      hmono (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hT)))
    have hle : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hTs), mul_nonneg hexp.le h₀]
  have h := hf.sub_le_exp_mul_sub_of_greedy hmono s k hs hT
  rw [neg_div, div_self (Nat.cast_pos.mpr hpos).ne'] at h
  nlinarith [mul_nonneg hexp.le h₀]

end IsSubmodular

end TauCeti
