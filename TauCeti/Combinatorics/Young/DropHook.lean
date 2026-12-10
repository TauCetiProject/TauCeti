/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Basic

/-!
# Removing the first row and column of a Young diagram

Removing the first row and the first column of a Young diagram `μ` and moving the remaining cells
one step up and one step left gives a Young diagram `YoungDiagram.dropHook μ`: its cell `(i, j)`
is the cell `(i + 1, j + 1)` of `μ`. The removed cells form the hook of the cell `(0, 0)`, so a
nonempty diagram has `hookLength μ (0, 0)` more cells than `dropHook μ`. Removing the hook
commutes with transposition.

## Main definitions

* `YoungDiagram.dropHook`: the diagram without its first row and first column.

## Main results

* `YoungDiagram.mem_dropHook`: `(i, j) ∈ dropHook μ ↔ (i + 1, j + 1) ∈ μ`.
* `YoungDiagram.transpose_dropHook`: `(dropHook μ).transpose = dropHook μ.transpose`.
* `YoungDiagram.card_eq_hookLength_add_card_dropHook`: for `(0, 0) ∈ μ`,
  `μ.card = hookLength μ (0, 0) + (dropHook μ).card`.

The construction is adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/Partitions/SelfConjugate.lean`.
-/

public section

open Finset

namespace YoungDiagram

/-- The Young diagram `μ` without its first row and its first column: the cell `(i, j)` belongs
to it exactly when `(i + 1, j + 1)` belongs to `μ`. -/
noncomputable def dropHook (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.preimage (Prod.map (· + 1) (· + 1))
    (Prod.map_injective.mpr ⟨add_left_injective 1, add_left_injective 1⟩).injOn
  isLowerSet a b hba ha := by
    rw [mem_coe, mem_preimage] at ha ⊢
    exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.add_le_add_right hba.1 1,
      Nat.add_le_add_right hba.2 1⟩) ha

/-- A cell `(i, j)` lies in the diagram with its first row and column removed exactly when
`(i + 1, j + 1)` lies in the original diagram. -/
@[simp]
theorem mem_dropHook {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ dropHook μ ↔ (i + 1, j + 1) ∈ μ := by
  rw [← mem_cells, dropHook, mem_preimage, Prod.map_apply, mem_cells]

/-- Removing the first row and column commutes with transposition. -/
theorem transpose_dropHook (μ : YoungDiagram) : (dropHook μ).transpose = dropHook μ.transpose :=
  SetLike.ext fun ⟨i, j⟩ ↦ by
    rw [mem_transpose, Prod.swap_prod_mk, mem_dropHook, mem_dropHook, mem_transpose,
      Prod.swap_prod_mk]

/-- A nonempty Young diagram is the disjoint union of the hook of its cell `(0, 0)`, its first
row and first column, and of the cells of `dropHook μ` moved one step down and one step right;
so it has `hookLength μ (0, 0)` more cells than `dropHook μ`. -/
theorem card_eq_hookLength_add_card_dropHook {μ : YoungDiagram} (h : (0, 0) ∈ μ) :
    μ.card = hookLength μ (0, 0) + (dropHook μ).card := by
  have hhook : hook μ (0, 0) = {c ∈ μ.cells | c.1 = 0 ∨ c.2 = 0} := by
    ext ⟨i, j⟩
    simp only [mem_hook, mem_filter, mem_cells, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hc, rfl, -⟩ | ⟨hc, rfl, -⟩)
      exacts [⟨h, Or.inl rfl⟩, ⟨hc, Or.inl rfl⟩, ⟨hc, Or.inr rfl⟩]
    · rintro ⟨hc, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        exacts [Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨hc, rfl, hj⟩)]
      · rcases Nat.eq_zero_or_pos i with rfl | hi
        exacts [Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨hc, rfl, hi⟩)]
  have hdrop : (dropHook μ).cells.map
      ⟨Prod.map (· + 1) (· + 1), Prod.map_injective.mpr
        ⟨add_left_injective 1, add_left_injective 1⟩⟩ =
      {c ∈ μ.cells | ¬(c.1 = 0 ∨ c.2 = 0)} := by
    ext ⟨i, j⟩
    simp only [mem_map, mem_filter, mem_cells, Function.Embedding.coeFn_mk, Prod.exists,
      Prod.map_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨mem_dropHook.mp hab, by omega⟩
    · rintro ⟨hc, hij⟩
      refine ⟨i - 1, j - 1, mem_dropHook.mpr ?_, by omega, by omega⟩
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
  have h := card_filter_add_card_filter_not (s := μ.cells) fun c ↦ c.1 = 0 ∨ c.2 = 0
  rw [← hhook, card_hook, ← hdrop, card_map] at h
  exact h.symm

end YoungDiagram
