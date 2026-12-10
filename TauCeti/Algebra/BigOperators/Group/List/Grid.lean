/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn

/-!
# Products along the boundary of a grid

If the two routes through each cell have equal products, then the two routes along
the boundary of the grid have equal products. Edge labels are multiplied in reverse
traversal order, as when labels act on the left.

The row and column inductions adapt `Mei/GroupTheory/Grid.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace List

/-- If the two routes through each cell of a rectangular grid give the same product,
then the two routes along its boundary also give the same product. The first edge of
each route is the rightmost factor. -/
theorem reverse_prod_ofFn_grid_eq {G : Type*} [Monoid G] {m n : ℕ}
    (horizontal : Fin m → Fin (n + 1) → G) (vertical : Fin (m + 1) → Fin n → G)
    (hcell : ∀ a b, vertical a.succ b * horizontal a b.castSucc =
      horizontal a b.succ * vertical a.castSucc b) :
    (ofFn (vertical (Fin.last m))).reverse.prod * (ofFn (horizontal · 0)).reverse.prod =
      (ofFn (horizontal · (Fin.last n))).reverse.prod * (ofFn (vertical 0)).reverse.prod := by
  let row (b : Fin (n + 1)) (k : ℕ) (hk : k ≤ m) :=
    (ofFn (fun a : Fin k => horizontal (Fin.castLE hk a) b)).reverse.prod
  let col (a : Fin (m + 1)) (k : ℕ) (hk : k ≤ n) :=
    (ofFn (fun b : Fin k => vertical a (Fin.castLE hk b))).reverse.prod
  have row_succ (b) (k) (hk : k + 1 ≤ m) :
      row b (k + 1) hk = horizontal ⟨k, by omega⟩ b * row b k (by omega) := by
    simp only [row, ofFn_succ', concat_eq_append, reverse_append, reverse_singleton,
      prod_append, prod_singleton]
    rfl
  have col_succ (a) (k) (hk : k + 1 ≤ n) :
      col a (k + 1) hk = vertical a ⟨k, by omega⟩ * col a k (by omega) := by
    simp only [col, ofFn_succ', concat_eq_append, reverse_append, reverse_singleton,
      prod_append, prod_singleton]
    rfl
  -- Slide a vertical edge along a horizontal row.
  have hrow (b : Fin n) (k : ℕ) (hk : k ≤ m) :
      vertical ⟨k, by omega⟩ b * row b.castSucc k hk =
        row b.succ k hk * vertical 0 b := by
    induction k with
    | zero => simp [row]
    | succ k ih =>
      have hc : vertical ⟨k + 1, by omega⟩ b * horizontal ⟨k, by omega⟩ b.castSucc =
          horizontal ⟨k, by omega⟩ b.succ * vertical ⟨k, by omega⟩ b := hcell ⟨k, by omega⟩ b
      rw [row_succ, row_succ, ← mul_assoc, hc, mul_assoc, ih (by omega), mul_assoc]
  -- Slide the bottom row through successive vertical edges.
  have hrect (k : ℕ) (hk : k ≤ n) :
      col (Fin.last m) k hk * row 0 m (Nat.le_refl _) =
        row ⟨k, by omega⟩ m (Nat.le_refl _) * col 0 k hk := by
    induction k with
    | zero => simp [col]
    | succ k ih =>
      have hs : vertical (Fin.last m) ⟨k, by omega⟩ * row ⟨k, by omega⟩ m (Nat.le_refl _) =
          row ⟨k + 1, by omega⟩ m (Nat.le_refl _) * vertical 0 ⟨k, by omega⟩ :=
        hrow ⟨k, by omega⟩ m (Nat.le_refl _)
      rw [col_succ, col_succ, mul_assoc, ih (by omega), ← mul_assoc, hs, mul_assoc]
  simpa [row, col, Fin.last] using hrect n (Nat.le_refl _)

end List
