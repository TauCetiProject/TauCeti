/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Algebraic operations on appended tuples

A tuple `Fin.snoc v x` is zero exactly when `v` and `x` are both zero. This is the `Fin.snoc`
counterpart of Mathlib's `Matrix.cons_eq_zero_iff` and `Matrix.cons_ne_zero_iff`. Inverting
(negating) a tuple `Fin.snoc p x` entrywise inverts (negates) both the initial tuple `p` and the
appended last entry `x`. Prepending `1` (`0`) to the tuple `Pi.mulSingle i x` (`Pi.single i x`)
gives `Pi.mulSingle i.succ x` (`Pi.single i.succ x`), the `Pi` counterpart of Mathlib's
`Finsupp.cons_zero_single_eq_single_succ`. Appending `1` (`0`) to it gives
`Pi.mulSingle i.castSucc x` (`Pi.single i.castSucc x`).

## Main results

* `Fin.snoc_eq_zero_iff`: `Fin.snoc v x = 0` if and only if `v = 0` and `x = 0`.
* `Fin.snoc_ne_zero_iff`: `Fin.snoc v x ≠ 0` if and only if `v ≠ 0` or `x ≠ 0`.
* `Fin.inv_snoc`, `Fin.neg_snoc`: inversion and negation commute with appending a last entry.
* `Fin.cons_one_mulSingle_eq_mulSingle_succ`, `Fin.cons_zero_single_eq_single_succ`: prepending
  `1` (`0`) to `Pi.mulSingle i x` (`Pi.single i x`) gives `Pi.mulSingle i.succ x`
  (`Pi.single i.succ x`).
* `Fin.snoc_mulSingle_one_eq_mulSingle_castSucc`, `Fin.snoc_single_zero_eq_single_castSucc`:
  appending `1` (`0`) to `Pi.mulSingle i x` (`Pi.single i x`) gives `Pi.mulSingle i.castSucc x`
  (`Pi.single i.castSucc x`).
-/

public section

namespace Fin

variable {n : ℕ} {α : Fin (n + 1) → Type*}

section Zero

variable [∀ i, Zero (α i)]

/-- Appending `x` to `v` gives the zero tuple if and only if `v` and `x` are both zero. -/
@[simp]
theorem snoc_eq_zero_iff {v : ∀ i : Fin n, α i.castSucc} {x : α (last n)} :
    snoc v x = 0 ↔ v = 0 ∧ x = 0 := by
  rw [← snoc_init_self (0 : ∀ i, α i), snoc_inj]
  simp [init_def, Pi.zero_def]

/-- Appending `x` to `v` gives a nonzero tuple if and only if `v` or `x` is nonzero. -/
theorem snoc_ne_zero_iff {v : ∀ i : Fin n, α i.castSucc} {x : α (last n)} :
    snoc v x ≠ 0 ↔ v ≠ 0 ∨ x ≠ 0 := by
  rw [Ne, snoc_eq_zero_iff, not_and_or]

end Zero

/-- Inverting an appended tuple inverts the initial tuple and the last entry. -/
@[to_additive (attr := simp)
  /-- Negating an appended tuple negates the initial tuple and the last entry. -/]
theorem inv_snoc [∀ j, Inv (α j)] (p : ∀ i : Fin n, α i.castSucc) (x : α (last n)) :
    (snoc p x)⁻¹ = snoc p⁻¹ x⁻¹ := by
  funext i
  refine lastCases ?_ (fun i ↦ ?_) i <;> simp

/-- Prepending `1` to the tuple `Pi.mulSingle i x` gives `Pi.mulSingle i.succ x`. -/
@[to_additive (attr := simp)
  /-- Prepending `0` to the tuple `Pi.single i x` gives `Pi.single i.succ x`. -/]
theorem cons_one_mulSingle_eq_mulSingle_succ [∀ j, One (α j)] (i : Fin n) (x : α i.succ) :
    cons (1 : α 0) (Pi.mulSingle i x) = Pi.mulSingle i.succ x := by
  funext j
  refine cases ?_ (fun k ↦ ?_) j
  · simp
  · obtain rfl | hki := eq_or_ne k i
    · simp
    · simp [Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne ((succ_injective n).ne hki)]

/-- Appending `1` to the tuple `Pi.mulSingle i x` gives `Pi.mulSingle i.castSucc x`. -/
@[to_additive (attr := simp)
  /-- Appending `0` to the tuple `Pi.single i x` gives `Pi.single i.castSucc x`. -/]
theorem snoc_mulSingle_one_eq_mulSingle_castSucc [∀ j, One (α j)] (i : Fin n)
    (x : α i.castSucc) :
    snoc (Pi.mulSingle i x : ∀ j : Fin n, α j.castSucc) (1 : α (last n)) =
      Pi.mulSingle i.castSucc x := by
  funext j
  refine lastCases ?_ (fun k ↦ ?_) j
  · simp
  · obtain rfl | hki := eq_or_ne k i
    · simp
    · simp [Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne ((castSucc_injective n).ne hki)]

end Fin
