/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Order.PFilter.Map

/-!
# Regression examples: pulling filters back along dense embeddings

Pulling a filter back along an order embedding with dense range needs the local range condition
of `Order.PFilter.comap`; density of the range is not enough, and neither is meeting the range
once.

* The inclusion of `{0}` into `ℕ` has dense range, but the filter of the numbers at least `1` has
  empty preimage.
* Doubling `ℕ → ℕ` is an order embedding with dense range. The filter of the numbers at least `1`
  meets its range, at `2`, but no even number in this filter lies below `1`.
-/

open Order PFilter Set

-- A dense inclusion may have empty preimage on a filter.
example : IsCoinitial (range fun _ : Unit ↦ (0 : ℕ)) ∧
    (fun _ : Unit ↦ (0 : ℕ)) ⁻¹' (principal (1 : ℕ) : Set ℕ) = ∅ := by
  refine ⟨fun n ↦ ⟨0, ⟨(), rfl⟩, n.zero_le⟩, ?_⟩
  ext
  simp

-- Meeting the range of a dense embedding once does not give the local range condition.
example :
    let e : ℕ ↪o ℕ :=
      OrderEmbedding.ofStrictMono (2 * ·) fun a b (h : a < b) ↦ by simp only; omega
    IsCoinitial (range e) ∧ (∃ q ∈ principal (1 : ℕ), q ∈ range e) ∧
      ¬∀ q ∈ principal (1 : ℕ), ∃ p, e p ∈ principal 1 ∧ e p ≤ q := by
  intro e
  have he (n : ℕ) : e n = 2 * n := congrFun (OrderEmbedding.coe_ofStrictMono _) n
  refine ⟨fun n ↦ ⟨0, ⟨0, by simp [he]⟩, n.zero_le⟩, ⟨2, by simp, 1, by simp [he]⟩, fun h ↦ ?_⟩
  obtain ⟨p, hp, hp1⟩ := h 1 (by simp)
  simp only [mem_principal, he] at hp hp1
  omega
