/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Algebraic operations on appended tuples

A tuple `Fin.snoc v x` is zero exactly when `v` and `x` are both zero. This is the `Fin.snoc`
counterpart of Mathlib's `Matrix.cons_eq_zero_iff` and `Matrix.cons_ne_zero_iff`. Inverting
(negating) a tuple `Fin.snoc p x` entrywise inverts (negates) both the initial tuple `p` and the
appended last entry `x`. Prepending `1` (`0`) to the tuple `Pi.mulSingle i x` (`Pi.single i x`)
gives `Pi.mulSingle i.succ x` (`Pi.single i.succ x`), the `Pi` counterpart of Mathlib's
`Finsupp.cons_zero_single_eq_single_succ`. The map `Fin.mergeLast` multiplies the last two entries
of a tuple.

## Main results

* `Fin.snoc_eq_zero_iff`: `Fin.snoc v x = 0` if and only if `v = 0` and `x = 0`.
* `Fin.snoc_ne_zero_iff`: `Fin.snoc v x ≠ 0` if and only if `v ≠ 0` or `x ≠ 0`.
* `Fin.inv_snoc`, `Fin.neg_snoc`: inversion and negation commute with appending a last entry.
* `Fin.cons_one_mulSingle_eq_mulSingle_succ`, `Fin.cons_zero_single_eq_single_succ`: prepending
  `1` (`0`) to `Pi.mulSingle i x` (`Pi.single i x`) gives `Pi.mulSingle i.succ x`
  (`Pi.single i.succ x`).
* `Fin.mergeLast`: the tuple with the product of the last two entries. `Fin.map_mergeLast`: a
  multiplicative map commutes with it.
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

section MergeLast

variable {M N F : Type*} [Mul M]

/-- The product of the last two entries of a tuple of `n + 2` elements, with the order
`(γ₀, …, γₙ, γₙ₊₁) ↦ (γ₀, …, γₙ γₙ₊₁)`. -/
def mergeLast (γ : Fin (n + 2) → M) : Fin (n + 1) → M :=
  contractNth (last n).castSucc (· * ·) γ

/-- The entries before the last one do not change. -/
@[simp]
theorem mergeLast_castSucc (γ : Fin (n + 2) → M) (i : Fin n) :
    mergeLast γ i.castSucc = γ i.castSucc.castSucc :=
  contractNth_apply_of_lt _ _ _ _ i.isLt

/-- The last entry is the product of the last two entries. -/
@[simp]
theorem mergeLast_last (γ : Fin (n + 2) → M) :
    mergeLast γ (last n) = γ (last n).castSucc * γ (last (n + 1)) :=
  contractNth_castSucc_last_apply_last (· * ·) γ

/-- Composition with a multiplicative map commutes with `Fin.mergeLast`. -/
theorem comp_mergeLast [Mul N] [FunLike F M N] [MulHomClass F M N] (φ : F)
    (γ : Fin (n + 2) → M) : φ ∘ mergeLast γ = mergeLast (φ ∘ γ) :=
  comp_contractNth (· * ·) (· * ·) (map_mul φ) _ γ

/-- A multiplicative map commutes with `Fin.mergeLast`. -/
theorem map_mergeLast [Mul N] [FunLike F M N] [MulHomClass F M N] (φ : F) (γ : Fin (n + 2) → M)
    (i : Fin (n + 1)) : φ (mergeLast γ i) = mergeLast (fun j ↦ φ (γ j)) i :=
  congrFun (comp_mergeLast φ γ) i

end MergeLast

end Fin
