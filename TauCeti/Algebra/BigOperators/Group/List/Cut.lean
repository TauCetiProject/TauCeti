/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn

/-!
# Ordered products along a cut

A nondecreasing path `0 = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = n` cuts a tuple `b₀, …, bₙ₋₁` of elements of a monoid
into consecutive, possibly empty, blocks. Multiplying out each block in order and then multiplying
the results in order gives the ordered product of the whole tuple
(`List.prod_ofFn_prod_ofFn_blocks`). Such cuts index the terms of the box tensor products of
bordered Floer theory, whose operations on a block of inputs multiply the block out.

## Main results

* `List.prod_ofFn_prod_ofFn_blocks`: the ordered product along a cut is the ordered product of the
  tuple.
-/

public section

namespace List

variable {M : Type*} [Monoid M]

/-- The ordered product of the entries `bᵢ, …, bⱼ₋₁` of a tuple is the product of the slice of
its list from `i` to `j`. -/
private theorem prod_ofFn_slice {n : ℕ} (b : Fin n → M) {i j : ℕ} (h : j ≤ n) :
    (ofFn fun l : Fin (j - i) => b ⟨i + l, by have := l.isLt; omega⟩).prod =
      (((ofFn b).drop i).take (j - i)).prod := by
  congr 1
  apply ext_getElem
  · simp only [length_ofFn, length_take, length_drop]
    omega
  · intro m h₁ h₂
    simp

/-- Consecutive slices multiply to the slice of their union. -/
private theorem slice_append {α : Type*} (l : List α) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (l.drop i).take (j - i) ++ (l.drop j).take (k - j) = (l.drop i).take (k - i) := by
  rw [show k - i = (j - i) + (k - j) by omega, take_add, drop_drop,
    show i + (j - i) = j by omega]

/-- **The ordered product along a nondecreasing cut.** If `x₀ ≤ x₁ ≤ ⋯ ≤ x_k ≤ n`, the ordered
product, over the blocks of the cut, of the ordered products of the slices from `xₜ` to `xₜ₊₁` is
the product of the slice from `x₀` to `x_k`. -/
private theorem prod_ofFn_prod_slice (l : List M) :
    ∀ {k : ℕ} (x : Fin (k + 1) → ℕ), (∀ t : Fin k, x t.castSucc ≤ x t.succ) →
      (ofFn fun t : Fin k =>
          ((l.drop (x t.castSucc)).take (x t.succ - x t.castSucc)).prod).prod =
        ((l.drop (x 0)).take (x (Fin.last k) - x 0)).prod
  | 0, x, _ => by simp
  | k + 1, x, hx => by
    rw [ofFn_succ', prod_concat]
    have ih := prod_ofFn_prod_slice l (k := k) (fun t => x t.castSucc)
      (fun t => by simpa using hx t.castSucc)
    simp only [Fin.castSucc_zero] at ih
    simp only [Fin.succ_castSucc, ih, Fin.succ_last, ← prod_append]
    -- The two slices are consecutive.
    have hmono : ∀ t : Fin (k + 2), x 0 ≤ x t := by
      intro t
      induction t using Fin.induction with
      | zero => exact le_rfl
      | succ t iht => exact iht.trans (hx t)
    have hlast := hx (Fin.last k)
    rw [Fin.succ_last] at hlast
    rw [slice_append l (hmono _) hlast]

/-- **The ordered product along a cut.** If `0 = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = n` cuts `b₀, …, bₙ₋₁` into
the consecutive, possibly empty, blocks `b_{xₜ}, …, b_{xₜ₊₁ - 1}`, the ordered product of the
ordered products of the blocks is `b₀ ⋯ bₙ₋₁`. -/
theorem prod_ofFn_prod_ofFn_blocks {n k : ℕ} (b : Fin n → M) (x : Fin (k + 1) → Fin (n + 1))
    (hx : ∀ t : Fin k, x t.castSucc ≤ x t.succ) (h₀ : x 0 = 0) (hk : x (Fin.last k) = Fin.last n) :
    (ofFn fun t : Fin k => (ofFn fun l : Fin ((x t.succ : ℕ) - x t.castSucc) =>
        b ⟨x t.castSucc + l, by have := (x t.succ).isLt; have := l.isLt; omega⟩).prod).prod =
      (ofFn b).prod := by
  simp only [fun t : Fin k => prod_ofFn_slice b (i := x t.castSucc) (Nat.lt_succ_iff.mp
    (x t.succ).isLt)]
  rw [prod_ofFn_prod_slice _ (fun t => (x t : ℕ)) fun t => hx t, h₀, hk]
  simp [take_of_length_le]

end List
