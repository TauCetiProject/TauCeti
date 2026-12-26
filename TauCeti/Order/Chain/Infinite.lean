/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Preorder.Chain
import Mathlib.Order.OrderIsoNat

/-!
# Infinite chains and increasing sequences

A partial order may have an infinite chain without having a strictly increasing sequence, as the
negative integers show. This does not happen if `<` is well-founded, for instance in an order graded
by `ℕ`: such an order has an infinite chain exactly when it has a strictly increasing sequence, that
is, an order embedding of `ℕ`.

## Main results

* `TauCeti.nonempty_nat_orderEmbedding_iff`: a partial order with well-founded `<` has an infinite
  chain exactly when `ℕ` embeds into it.
-/

public section

open Set

/-- A partial order with well-founded `<` has an infinite chain exactly when `ℕ` embeds into it. -/
theorem TauCeti.nonempty_nat_orderEmbedding_iff {α : Type*} [PartialOrder α] [WellFoundedLT α] :
    Nonempty (ℕ ↪o α) ↔ ∃ C : Set α, IsChain (· ≤ ·) C ∧ C.Infinite := by
  refine ⟨fun ⟨f⟩ ↦ ⟨range f, f.monotone.isChain_range, infinite_range_of_injective f.injective⟩,
    fun ⟨C, hC, hinf⟩ ↦ ?_⟩
  by_contra h
  -- Without an increasing sequence `>` is well-founded too, and then all chains are finite.
  have : WellFoundedGT α := by
    rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
    exact ⟨fun f ↦ h ⟨.ofStrictMono f fun _ _ hab ↦ f.map_rel_iff.2 hab⟩⟩
  exact hinf hC.lt_of_le.finite_of_wellFoundedLT_of_wellFoundedGT
