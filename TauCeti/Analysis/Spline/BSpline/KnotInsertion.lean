/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Knot insertion for B-splines (Boehm's formula)

Inserting a knot `u ∈ [t l, t (l + 1))` into a nondecreasing knot sequence `t` gives the knot
sequence `insertKnot t l u`, which is `t 0, …, t l, u, t (l + 1), …`. Boehm's formula expresses
every B-spline of degree `k` on the coarse knots as a combination of two consecutive B-splines on
the refined knots, with weights `boehmWeight t k l u j` in `[0, 1]`:
`N_{j,k} = ω_j N'_{j,k} + (1 - ω_{j+1}) N'_{j+1,k}`. Here `ω_j` is `1` for `j + k ≤ l`, `0` for
`j > l`, and `(u - t j) / (t (j + k) - t j)` in between. Summing against coefficients gives the
coefficients of a spline on the refined knots.

The identity holds for every index `j` and every point `x`, also at repeated knots, where the
B-splines are defined by the Cox–de Boor recurrence with the convention `x / 0 = 0`.

## Main definitions

* `TauCeti.insertKnot t l u`: the knot sequence `t` with `u` inserted after `t l`.
* `TauCeti.boehmWeight t k l u j`: Boehm's weight of the coarse B-spline `j` of degree `k`.

## Main results

* `TauCeti.monotone_insertKnot`: inserting `u ∈ [t l, t (l + 1)]` keeps a knot sequence
  nondecreasing.
* `TauCeti.insertKnot_le`, `TauCeti.le_insertKnot_add_one`: the refined knots interlace the
  coarse ones, `t' i ≤ t i ≤ t' (i + 1)`.
* `TauCeti.boehmWeight_mem_Icc`: for `u ∈ [t l, t (l + 1)]`, the weights lie in `[0, 1]`.
* `TauCeti.bSpline_eq_boehm`: Boehm's knot insertion formula.
* `TauCeti.sum_mul_bSpline_eq_sum_insertKnot`: the coefficients of a spline after knot
  insertion.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  (10.2)–(10.4), p. 163.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem S.2, p. 527.
-/

public section

open Finset Set

namespace TauCeti

/-- The knot sequence obtained from `t` by inserting `u` after `t l`:
`t 0, …, t l, u, t (l + 1), …`. -/
def insertKnot (t : ℕ → ℝ) (l : ℕ) (u : ℝ) : ℕ → ℝ :=
  fun i => if i ≤ l then t i else if i = l + 1 then u else t (i - 1)

/-- Unfolding `insertKnot`: position `i` holds `t i` for `i ≤ l`, `u` for `i = l + 1`, and
`t (i - 1)` after that. -/
theorem insertKnot_def (t : ℕ → ℝ) (l : ℕ) (u : ℝ) (i : ℕ) :
    insertKnot t l u i = if i ≤ l then t i else if i = l + 1 then u else t (i - 1) :=
  (rfl)

/-- The knots up to `t l` are unchanged by inserting a knot after `t l`. -/
theorem insertKnot_of_le (t : ℕ → ℝ) {l i : ℕ} (u : ℝ) (h : i ≤ l) :
    insertKnot t l u i = t i := by
  simp [insertKnot_def, h]

/-- The inserted knot sits at position `l + 1`. -/
@[simp]
theorem insertKnot_self_add_one (t : ℕ → ℝ) (l : ℕ) (u : ℝ) : insertKnot t l u (l + 1) = u := by
  simp [insertKnot_def]

/-- The knots after `t l` move one place to the right. -/
theorem insertKnot_add_one_of_lt (t : ℕ → ℝ) {l i : ℕ} (u : ℝ) (h : l < i) :
    insertKnot t l u (i + 1) = t i := by
  simp [insertKnot_def, show ¬i + 1 ≤ l by omega, show i ≠ l by omega]

/-- Inserting `u ∈ [t l, t (l + 1)]` into a nondecreasing knot sequence after `t l` gives a
nondecreasing knot sequence. -/
theorem monotone_insertKnot {t : ℕ → ℝ} (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Icc (t l) (t (l + 1))) : Monotone (insertKnot t l u) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rcases lt_trichotomy i l with h | rfl | h
  · rw [insertKnot_of_le t u h.le, insertKnot_of_le t u h]
    exact ht (Nat.le_succ i)
  · rw [insertKnot_of_le t u le_rfl, insertKnot_self_add_one]
    exact hu.1
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [insertKnot_add_one_of_lt t u (by omega : l < m + 1)]
    rcases (show l ≤ m by omega).eq_or_lt with rfl | hm
    · rw [insertKnot_self_add_one]
      exact hu.2
    · rw [insertKnot_add_one_of_lt t u hm]
      exact ht (Nat.le_succ m)

/-- For `u ≤ t (l + 1)` and nondecreasing `t`, each knot of `insertKnot t l u` is at most the knot
of `t` with the same index. -/
theorem insertKnot_le {t : ℕ → ℝ} (ht : Monotone t) {l : ℕ} {u : ℝ} (hu : u ≤ t (l + 1))
    (i : ℕ) : insertKnot t l u i ≤ t i := by
  rw [insertKnot_def]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact h₂ ▸ hu
  · exact ht (Nat.sub_le i 1)

/-- For `t l ≤ u` and nondecreasing `t`, each knot of `t` is at most the next knot of
`insertKnot t l u`. Together with `TauCeti.insertKnot_le`, the two sequences interlace. -/
theorem le_insertKnot_add_one {t : ℕ → ℝ} (ht : Monotone t) {l : ℕ} {u : ℝ} (hu : t l ≤ u)
    (i : ℕ) : t i ≤ insertKnot t l u (i + 1) := by
  rw [insertKnot_def]
  split_ifs with h₁ h₂
  · exact ht (Nat.le_succ i)
  · rwa [show i = l by omega]
  · simp

/-- Boehm's weight of the B-spline `j` of degree `k` for inserting `u ∈ [t l, t (l + 1))`:
`1` for `j + k ≤ l`, `0` for `j > l`, and `(u - t j) / (t (j + k) - t j)` in between. -/
noncomputable def boehmWeight (t : ℕ → ℝ) (k l : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  if j + k ≤ l then 1 else if l < j then 0 else (u - t j) / (t (j + k) - t j)

/-- Unfolding `boehmWeight`. -/
theorem boehmWeight_def (t : ℕ → ℝ) (k l : ℕ) (u : ℝ) (j : ℕ) :
    boehmWeight t k l u j =
      if j + k ≤ l then 1 else if l < j then 0 else (u - t j) / (t (j + k) - t j) :=
  (rfl)

/-- Boehm's weight is `1` when the last knot index `j + k + 1` is at most `l + 1`. -/
theorem boehmWeight_of_add_le (t : ℕ → ℝ) {k l j : ℕ} (u : ℝ) (h : j + k ≤ l) :
    boehmWeight t k l u j = 1 := by
  simp [boehmWeight_def, h]

/-- Boehm's weight is `0` for the B-splines whose first knot lies after `t l`. -/
theorem boehmWeight_of_lt (t : ℕ → ℝ) {k l j : ℕ} (u : ℝ) (h : l < j) :
    boehmWeight t k l u j = 0 := by
  simp [boehmWeight_def, h, show ¬j + k ≤ l by omega]

/-- Boehm's weight of a B-spline whose knots straddle the inserted knot. -/
theorem boehmWeight_of_le_of_lt (t : ℕ → ℝ) {k l j : ℕ} (u : ℝ) (h₁ : j ≤ l) (h₂ : l < j + k) :
    boehmWeight t k l u j = (u - t j) / (t (j + k) - t j) := by
  simp [boehmWeight_def, show ¬j + k ≤ l by omega, show ¬l < j by omega]

/-- For `u ∈ [t l, t (l + 1)]` and nondecreasing knots, Boehm's weights lie in `[0, 1]`. -/
theorem boehmWeight_mem_Icc {t : ℕ → ℝ} (ht : Monotone t) (k l : ℕ) {u : ℝ}
    (hu : u ∈ Icc (t l) (t (l + 1))) (j : ℕ) : boehmWeight t k l u j ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt (j + k) l with h | h
  · simp [boehmWeight_of_add_le t u h]
  rcases lt_or_ge l j with h' | h'
  · simp [boehmWeight_of_lt t u h']
  rw [boehmWeight_of_le_of_lt t u h' h]
  have h₁ : t j ≤ u := (ht h').trans hu.1
  have h₂ : u ≤ t (j + k) := hu.2.trans (ht h)
  have hd := sub_nonneg.2 (h₁.trans h₂)
  exact ⟨div_nonneg (sub_nonneg.2 h₁) hd, div_le_one_of_le₀ (sub_le_sub h₂ le_rfl) hd⟩

/-- Boehm's identity at degree `0`: the indicator of `[t j, t (j + 1))` splits at the inserted
knot. -/
private theorem bSpline_zero_eq_boehm {t : ℕ → ℝ} {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (j : ℕ) (x : ℝ) :
    bSpline t 0 j x = boehmWeight t 0 l u j * bSpline (insertKnot t l u) 0 j x +
      (1 - boehmWeight t 0 l u (j + 1)) * bSpline (insertKnot t l u) 0 (j + 1) x := by
  simp only [bSpline_zero]
  rcases lt_trichotomy j l with h | rfl | h
  · rw [boehmWeight_of_add_le t u (by omega), boehmWeight_of_add_le t u (by omega),
      insertKnot_of_le t u h.le, insertKnot_of_le t u (by omega : j + 1 ≤ l)]
    ring
  · rw [boehmWeight_of_add_le t u (by omega), boehmWeight_of_lt t u (by omega),
      insertKnot_of_le t u le_rfl, insertKnot_self_add_one, insertKnot_add_one_of_lt t u (by omega)]
    rcases lt_or_ge x u with hx | hx
    · simp [hx, not_le.2 hx, hx.trans hu.2]
    · simp [not_lt.2 hx, hx, hu.1.trans hx]
  · rw [boehmWeight_of_lt t u h, boehmWeight_of_lt t u (by omega),
      insertKnot_add_one_of_lt t u h, insertKnot_add_one_of_lt t u (by omega)]
    ring

/-- The coefficient of `N'_{j,k}` in Boehm's identity at degree `k + 1`. -/
private theorem boehm_coeff_left {t : ℕ → ℝ} {k l : ℕ} {u x : ℝ} {j : ℕ}
    (hx : x ∈ Ico (insertKnot t l u j) (insertKnot t l u (j + k + 1))) :
    (x - t j) / (t (j + k + 1) - t j) * boehmWeight t k l u j =
      boehmWeight t (k + 1) l u j * ((x - insertKnot t l u j) /
        (insertKnot t l u (j + k + 1) - insertKnot t l u j)) := by
  rcases lt_or_ge l j with h | h
  · rw [boehmWeight_of_lt t u h, boehmWeight_of_lt t u h, mul_zero, zero_mul]
  rw [insertKnot_of_le t u h] at hx ⊢
  rcases lt_trichotomy (j + k) l with h' | h' | h'
  · rw [boehmWeight_of_add_le t u h'.le, boehmWeight_of_add_le t u (by omega),
      insertKnot_of_le t u (by omega : j + k + 1 ≤ l)]
    ring
  · rw [boehmWeight_of_add_le t u h'.le, boehmWeight_of_le_of_lt t u h (by omega),
      ← add_assoc, h', insertKnot_self_add_one]
    rw [h', insertKnot_self_add_one] at hx
    have h₁ : u - t j ≠ 0 := (sub_pos.2 (hx.1.trans_lt hx.2)).ne'
    field_simp
  · rw [boehmWeight_of_le_of_lt t u h h', boehmWeight_of_le_of_lt t u h (by omega),
      ← add_assoc, insertKnot_add_one_of_lt t u h']
    ring

/-- The coefficient of `N'_{j+2,k}` in Boehm's identity at degree `k + 1`. -/
private theorem boehm_coeff_right {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} {u x : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) {j : ℕ}
    (hx : x ∈ Ico (insertKnot t l u (j + 1 + 1)) (insertKnot t l u (j + 1 + 1 + k + 1))) :
    (t (j + k + 2) - x) / (t (j + k + 2) - t (j + 1)) * (1 - boehmWeight t k l u (j + 1 + 1)) =
      (1 - boehmWeight t (k + 1) l u (j + 1)) *
        ((insertKnot t l u (j + 1 + k + 2) - x) /
          (insertKnot t l u (j + 1 + k + 2) - insertKnot t l u (j + 1 + 1))) := by
  rw [show j + 1 + 1 + k + 1 = j + 1 + k + 2 by omega] at hx
  rcases le_or_gt (j + k + 2) l with h | h
  · rw [boehmWeight_of_add_le t u (by omega), boehmWeight_of_add_le t u (by omega)]
    ring
  rw [show j + 1 + k + 2 = j + k + 2 + 1 by omega, insertKnot_add_one_of_lt t u h] at hx ⊢
  rcases lt_trichotomy (j + 1) l with h' | h' | h'
  · rw [boehmWeight_of_le_of_lt (j := j + 1 + 1) (k := k) t u (by omega) (by omega),
      boehmWeight_of_le_of_lt (j := j + 1) (k := k + 1) t u h'.le (by omega)]
    rw [insertKnot_of_le t u (by omega : j + 1 + 1 ≤ l)] at hx ⊢
    have h₁ : t (j + 1) ≤ t (j + 1 + 1) := ht (by omega)
    have h₂ : t (j + k + 2) - t (j + 1 + 1) ≠ 0 := (sub_pos.2 (hx.1.trans_lt hx.2)).ne'
    have h₃ : t (j + k + 2) - t (j + 1) ≠ 0 := (sub_pos.2 (h₁.trans_lt
      (hx.1.trans_lt hx.2))).ne'
    rw [show j + 1 + 1 + k = j + k + 2 by omega, show j + 1 + (k + 1) = j + k + 2 by omega]
    field_simp
    ring
  · subst h'
    rw [boehmWeight_of_lt t u (by omega), boehmWeight_of_le_of_lt t u le_rfl (by omega)]
    rw [insertKnot_self_add_one] at hx ⊢
    have h₂ : t (j + k + 2) - u ≠ 0 := (sub_pos.2 (hx.1.trans_lt hx.2)).ne'
    have h₃ : t (j + k + 2) - t (j + 1) ≠ 0 := (sub_pos.2 (hu.1.trans_lt
      (hx.1.trans_lt hx.2))).ne'
    rw [show j + 1 + (k + 1) = j + k + 2 by omega]
    field_simp
    ring
  · rw [boehmWeight_of_lt t u (by omega), boehmWeight_of_lt t u (by omega),
      insertKnot_add_one_of_lt t u (by omega : l < j + 1)]
    ring

/-- The coefficient of `N'_{j+1,k}` in Boehm's identity at degree `k + 1`. -/
private theorem boehm_coeff_mid {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} {u x : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) {j : ℕ}
    (hx : x ∈ Ico (insertKnot t l u (j + 1)) (insertKnot t l u (j + 1 + k + 1))) :
    (x - t j) / (t (j + k + 1) - t j) * (1 - boehmWeight t k l u (j + 1)) +
        (t (j + k + 2) - x) / (t (j + k + 2) - t (j + 1)) * boehmWeight t k l u (j + 1) =
      boehmWeight t (k + 1) l u j * ((insertKnot t l u (j + k + 2) - x) /
          (insertKnot t l u (j + k + 2) - insertKnot t l u (j + 1))) +
        (1 - boehmWeight t (k + 1) l u (j + 1)) * ((x - insertKnot t l u (j + 1)) /
          (insertKnot t l u (j + 1 + k + 1) - insertKnot t l u (j + 1))) := by
  rw [show j + 1 + k + 1 = j + k + 2 by omega] at hx ⊢
  rcases lt_or_ge l j with h | h
  · rw [boehmWeight_of_lt t u h, boehmWeight_of_lt t u (by omega),
      boehmWeight_of_lt t u (by omega), insertKnot_add_one_of_lt t u h,
      show j + k + 2 = j + k + 1 + 1 by omega, insertKnot_add_one_of_lt t u (by omega)]
    ring
  rcases h.eq_or_lt with rfl | h
  · rw [boehmWeight_of_lt (k := k) t u (by omega), boehmWeight_of_le_of_lt t u le_rfl (by omega),
      boehmWeight_of_lt (k := k + 1) t u (by omega)]
    rw [insertKnot_self_add_one, show j + k + 2 = j + k + 1 + 1 by omega,
      insertKnot_add_one_of_lt t u (by omega)] at hx ⊢
    have h₁ : t (j + k + 1) - u ≠ 0 := (sub_pos.2 (hx.1.trans_lt hx.2)).ne'
    have h₂ : t (j + k + 1) - t j ≠ 0 := (sub_pos.2 (hu.1.trans_lt
      (hx.1.trans_lt hx.2))).ne'
    rw [show j + (k + 1) = j + k + 1 by omega]
    field_simp
    ring
  rw [insertKnot_of_le t u h] at hx ⊢
  rcases lt_trichotomy (j + k + 1) l with h' | h' | h'
  · rw [boehmWeight_of_add_le t u (by omega), boehmWeight_of_add_le t u (by omega),
      boehmWeight_of_add_le t u (by omega), insertKnot_of_le t u (by omega : j + k + 2 ≤ l)]
    ring
  · rw [boehmWeight_of_add_le (j := j + 1) (k := k) t u (by omega),
      boehmWeight_of_add_le (j := j) (k := k + 1) t u (by omega),
      boehmWeight_of_le_of_lt t u h (by omega)]
    rw [show j + k + 2 = l + 1 by omega, insertKnot_self_add_one] at hx ⊢
    have h₁ : u - t (j + 1) ≠ 0 := (sub_pos.2 (hx.1.trans_lt hx.2)).ne'
    have h₂ : t (l + 1) - t (j + 1) ≠ 0 := (sub_pos.2 ((hx.1.trans_lt hx.2).trans hu.2)).ne'
    rw [show j + 1 + (k + 1) = l + 1 by omega]
    field_simp
    ring
  · rw [boehmWeight_of_le_of_lt (j := j + 1) (k := k) t u h (by omega),
      boehmWeight_of_le_of_lt (j := j) (k := k + 1) t u h.le (by omega),
      boehmWeight_of_le_of_lt (j := j + 1) (k := k + 1) t u h (by omega)]
    rw [show j + k + 2 = j + k + 1 + 1 by omega, insertKnot_add_one_of_lt t u h'] at hx ⊢
    have hp : t j ≤ t (j + 1) := ht (by omega)
    have h₁ : t (j + k + 1) - t (j + 1) ≠ 0 := (sub_pos.2 (hx.1.trans_lt hx.2)).ne'
    have h₂ : t (j + k + 1) - t j ≠ 0 := (sub_pos.2 (hp.trans_lt (hx.1.trans_lt hx.2))).ne'
    have h₃ : t (j + k + 1 + 1) - t (j + 1) ≠ 0 :=
      (sub_pos.2 ((hx.1.trans_lt hx.2).trans_le (ht (by omega)))).ne'
    rw [show j + 1 + k = j + k + 1 by omega, show j + (k + 1) = j + k + 1 by omega,
      show j + 1 + (k + 1) = j + k + 1 + 1 by omega]
    field_simp
    ring

/-- Boehm's identity for every index and every point, by induction on the degree. -/
private theorem bSpline_eq_boehm_aux {t : ℕ → ℝ} (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (k j : ℕ) (x : ℝ) :
    bSpline t k j x = boehmWeight t k l u j * bSpline (insertKnot t l u) k j x +
      (1 - boehmWeight t k l u (j + 1)) * bSpline (insertKnot t l u) k (j + 1) x := by
  have ht' := monotone_insertKnot ht (Ico_subset_Icc_self hu)
  induction k generalizing j with
  | zero => exact bSpline_zero_eq_boehm hu j x
  | succ k ih =>
    have key : ∀ (i : ℕ) (c₁ c₂ : ℝ),
        (x ∈ Ico (insertKnot t l u i) (insertKnot t l u (i + k + 1)) → c₁ = c₂) →
          c₁ * bSpline (insertKnot t l u) k i x = c₂ * bSpline (insertKnot t l u) k i x := by
      intro i c₁ c₂ h
      by_cases hx : x ∈ Ico (insertKnot t l u i) (insertKnot t l u (i + k + 1))
      · rw [h hx]
      · rw [bSpline_eq_zero_of_notMem ht' k i hx, mul_zero, mul_zero]
    have e₁ := key j _ _ boehm_coeff_left
    have e₂ := key (j + 1) _ _ (boehm_coeff_mid ht hu)
    have e₃ := key (j + 1 + 1) _ _ (boehm_coeff_right ht hu)
    rw [bSpline_succ, ih j, ih (j + 1), bSpline_succ, bSpline_succ]
    linear_combination e₁ + e₂ + e₃

/-- **Boehm's knot insertion.** Insert `u ∈ [t l, t (l + 1))` into a nondecreasing knot sequence
`t` after `t l`. Then Boehm's weights `ω_j` lie in `[0, 1]`, and every B-spline of degree `k` on
`t` is a combination of two consecutive B-splines `N'` on the refined knots:
`N_{j,k} = ω_j N'_{j,k} + (1 - ω_{j+1}) N'_{j+1,k}` at every point. -/
theorem bSpline_eq_boehm {t : ℕ → ℝ} (ht : Monotone t) (k l : ℕ) {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) :
    (∀ j, boehmWeight t k l u j ∈ Icc (0 : ℝ) 1) ∧
      ∀ (j : ℕ) (x : ℝ), bSpline t k j x =
        boehmWeight t k l u j * bSpline (insertKnot t l u) k j x +
          (1 - boehmWeight t k l u (j + 1)) * bSpline (insertKnot t l u) k (j + 1) x :=
  ⟨boehmWeight_mem_Icc ht k l (Ico_subset_Icc_self hu), bSpline_eq_boehm_aux ht hu k⟩

/-- **Refined coefficients.** Insert `u ∈ [t l, t (l + 1))` into a nondecreasing knot sequence
`t` after `t l`. A spline `∑_{j<n} c_j N_{j,k}` on `t` is the spline `∑_{j ≤ n} d_j N'_{j,k}`
on the refined knots, with `d_j = ω_j c_j + (1 - ω_j) c_{j-1}` and `c_{-1} = c_n = 0`. -/
theorem sum_mul_bSpline_eq_sum_insertKnot {t : ℕ → ℝ} (ht : Monotone t) (k l : ℕ) {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    ∑ j ∈ range n, c j * bSpline t k j x =
      ∑ j ∈ range (n + 1), (boehmWeight t k l u j * (if j < n then c j else 0) +
        (1 - boehmWeight t k l u j) * (if j = 0 then 0 else c (j - 1))) *
          bSpline (insertKnot t l u) k j x := by
  simp only [add_mul, sum_add_distrib]
  rw [sum_range_succ, sum_range_succ']
  simp only [lt_irrefl, ↓reduceIte, mul_zero, zero_mul, add_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [mem_range.mp hj, ↓reduceIte]
  rw [bSpline_eq_boehm_aux ht hu k j x]
  ring

end TauCeti
