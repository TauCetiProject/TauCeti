/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Cutting a finite set into ordered blocks

A finite set `H` in a linear order, listed in increasing order, can be cut into consecutive blocks
of prescribed sizes `y 0, y 1, …`, as long as the sizes add up to at most `#H`.

## Main results

* `Finset.exists_orderedBlocks_of_sum_le_card`: the blocks exist, each lying entirely below the
  next.
-/

public section

namespace Finset

/-- If `∑ i, y i ≤ #H`, then `H` contains blocks `D 0, D 1, …` of sizes `y 0, y 1, …`, each lying
entirely below the next. -/
theorem exists_orderedBlocks_of_sum_le_card {α : Type*} [LinearOrder α] {m : ℕ} (H : Finset α)
    (y : Fin m → ℕ) (hy : ∑ i, y i ≤ #H) :
    ∃ D : Fin m → Finset α, (∀ j, D j ⊆ H) ∧ (∀ j, #(D j) = y j) ∧
      ∀ i j, i < j → ∀ a ∈ D i, ∀ b ∈ D j, a < b := by
  -- Block `j` takes the positions from `s j` up to `s j + y j` in the increasing list of `H`.
  let s (j : Fin m) : ℕ := ∑ i ∈ Iio j, y i
  have hs {j : Fin m} {T : Finset (Fin m)} (hT : insert j (Iio j) ⊆ T) :
      s j + y j ≤ ∑ i ∈ T, y i := by
    rw [add_comm, ← sum_insert (by simp : j ∉ Iio j)]
    exact sum_le_sum_of_subset hT
  have hle (j : Fin m) : ∀ k ∈ Ico (s j) (s j + y j), k < #H := fun k hk ↦
    (mem_Ico.1 hk).2.trans_le ((hs (subset_univ _)).trans hy)
  refine ⟨fun j ↦ (attachFin _ (hle j)).map (H.orderEmbOfFin rfl).toEmbedding, fun j b hb ↦ ?_,
    fun j ↦ by simp, fun i j hij a ha b hb ↦ ?_⟩
  · obtain ⟨p, -, rfl⟩ := mem_map.1 hb
    exact H.orderEmbOfFin_mem rfl p
  · obtain ⟨p, hp, rfl⟩ := mem_map.1 ha
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hb
    have hij' : s i + y i ≤ s j := hs (insert_subset (mem_Iio.2 hij) (Iio_subset_Iio hij.le))
    rw [mem_attachFin, mem_Ico] at hp hq
    exact (H.orderEmbOfFin rfl).lt_iff_lt.2 (Fin.lt_def.2 (by omega))

end Finset
