/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Order.Fin.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.LinearLocallyFinite

/-!
# Refinement of a finite subdivision

A monotone family `τ : Fin (N + 1) → β` of points in a linear order cuts `(τ 0, τ N]` into the cells
`(τ k, τ (k + 1)]`. The cells are pairwise disjoint, also in a preorder
(`Monotone.pairwise_disjoint_on_Ioc_castSucc_succ`), and if every point of `τ` is a point of a
second monotone family `σ`, then every cell of `τ` is a union of cells of `σ`
(`Monotone.exists_Ioc_castSucc_succ_eq_biUnion`).
-/

public section

open Function Set

variable {β : Type*} {N M : ℕ} {τ : Fin (N + 1) → β} {σ : Fin (M + 1) → β}

/-- The cells `(τ k, τ (k + 1)]` of a finite monotone subdivision are pairwise disjoint. -/
theorem Monotone.pairwise_disjoint_on_Ioc_castSucc_succ [Preorder β] (hτ : Monotone τ) :
    Pairwise (Disjoint on fun k : Fin N ↦ Ioc (τ k.castSucc) (τ k.succ)) := by
  intro i j hij
  simpa [onFun] using
    hτ.pairwise_disjoint_on_Ioc_succ.comp_of_injective (Fin.castSucc_injective N) hij

/-- If every point of the subdivision `τ` is a point of the monotone subdivision `σ`, then every
cell of `τ` is a union of cells of `σ`. -/
theorem Monotone.exists_Ioc_castSucc_succ_eq_biUnion [LinearOrder β] (hσ : Monotone σ)
    (h : range τ ⊆ range σ) (k : Fin N) :
    ∃ J : Set (Fin M), Ioc (τ k.castSucc) (τ k.succ) = ⋃ j ∈ J, Ioc (σ j.castSucc) (σ j.succ) := by
  obtain ⟨a, ha⟩ := h (mem_range_self k.castSucc)
  obtain ⟨b, hb⟩ := h (mem_range_self k.succ)
  -- The cells of `σ` between the endpoints `σ a` and `σ b` have union `(σ a, σ b]`.
  refine ⟨{j | j.castSucc ∈ Ico a b}, ?_⟩
  rw [← ha, ← hb, ← hσ.biUnion_Ico_Ioc_map_succ a b]
  ext x
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hi.2.trans_le (Fin.le_last b)).ne
    exact ⟨j, hi, by simpa using hx⟩
  · rintro ⟨j, hj, hx⟩
    exact ⟨j.castSucc, hj, by simpa using hx⟩
