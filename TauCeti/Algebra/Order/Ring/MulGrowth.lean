/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic
import TauCeti.Data.Fin.Basic

/-!
# Sequences with multiplicative growth

A sequence `h` in an ordered semiring with `L ≤ h 0` for some `L > 0`, and
`M h k ≤ h (k + 1)` for some `M ≥ 1`, is positive and monotone
(`TauCeti.forall_pos_and_monotone_of_mul_le`). This is how a sequence of heights growing by a
fixed factor is seen to be positive and monotone.

A finite sequence `f` indexed by `Fin n` with `f i ≤ r * f j` for successive `i` and `j`, where
`0 ≤ r`, satisfies `f i ≤ r ^ (j - i) * f j` for all `i ≤ j`
(`TauCeti.le_pow_sub_mul_of_forall_covBy`).

A finite sequence `w 0, …, w m` with `C w (i + 1) ≤ w i` for some `C ≥ 0` decreases geometrically:
`C ^ (m - i) w m ≤ w i` (`TauCeti.pow_sub_mul_le_of_mul_succ_le`).
-/

public section

namespace TauCeti

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- A sequence `h` with `L ≤ h 0` and `M h k ≤ h (k + 1)` for `M ≥ 1` and `L > 0` is positive and
monotone. -/
theorem forall_pos_and_monotone_of_mul_le {h : ℕ → R} {M L : R} (hM : 1 ≤ M) (hL : 0 < L)
    (h₀ : L ≤ h 0) (hh : ∀ k, M * h k ≤ h (k + 1)) : (∀ k, 0 < h k) ∧ Monotone h := by
  have hpos : ∀ k, 0 < h k := by
    intro k
    induction k with
    | zero => exact hL.trans_le h₀
    | succ k ih => exact ih.trans_le ((le_mul_of_one_le_left ih.le hM).trans (hh k))
  exact ⟨hpos, monotone_nat_of_le_succ fun k ↦ (le_mul_of_one_le_left (hpos k).le hM).trans (hh k)⟩

/-- If each term of a finite sequence is at most `r ≥ 0` times the next one, then `f i` is at most
`r ^ (j - i)` times `f j` for all `i ≤ j`. -/
theorem le_pow_sub_mul_of_forall_covBy {α : Type*} [MonoidWithZero α] [Preorder α] [PosMulMono α]
    {n : ℕ} {f : Fin n → α} {r : α} (hr : 0 ≤ r) (h : ∀ i j, i ⋖ j → f i ≤ r * f j)
    {i j : Fin n} (hij : i ≤ j) : f i ≤ r ^ (j.val - i.val) * f j := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hij)
  rw [hm, Nat.add_sub_cancel_left]
  induction m generalizing i with
  | zero => simp [Fin.ext (hm.trans (Nat.add_zero _))]
  | succ m ih =>
    let k : Fin n := ⟨i.val + 1, by omega⟩
    have hik : i ⋖ k := Fin.covBy_of_val_add_one_eq rfl
    calc f i ≤ r * f k := h i k hik
      _ ≤ r * (r ^ m * f j) := mul_le_mul_of_nonneg_left
          (ih (Fin.le_def.2 (by simp only [k]; omega)) (by simp only [k]; omega)) hr
      _ = r ^ (m + 1) * f j := by rw [pow_succ', mul_assoc]

/-- If `C * w (i + 1) ≤ w i` for `i < m`, with `C ≥ 0`, then `C ^ (m - i) * w m ≤ w i` for
`i ≤ m`. -/
theorem pow_sub_mul_le_of_mul_succ_le {R : Type*} [MonoidWithZero R] [Preorder R] [PosMulMono R]
    {w : ℕ → R} {C : R} {m : ℕ} (hC : 0 ≤ C) (hw : ∀ i < m, C * w (i + 1) ≤ w i) {i : ℕ}
    (hi : i ≤ m) : C ^ (m - i) * w m ≤ w i := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    rw [← Nat.succ_sub_succ m i, Nat.succ_sub hi, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hC).trans (hw i hi)

end TauCeti
