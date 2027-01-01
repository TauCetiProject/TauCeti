/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Scale
import TauCeti.Combinatorics.Young.Partitions

/-!
# The Young diagram of a partition with every part multiplied

Multiplying every part of a partition `ν` by `m ≠ 0` (`Nat.Partition.scale`) stretches each row of
its Young diagram by the factor `m`: the cell `(i, j)` of the diagram of `m ν` lies over the cell
`(i, j / m)` of the diagram of `ν`, row `i` becomes `m` times as long, and column `j` is as long as
column `j / m` of the diagram of `ν`.

## Main results

* `YoungDiagram.ofPartition_scale_zero`: for `m = 0` the diagram is empty.
* `YoungDiagram.mem_ofPartition_scale`: the cell `(i, j)` lies in the diagram of `m ν` exactly
  when `(i, j / m)` lies in the diagram of `ν`.
* `YoungDiagram.rowLen_ofPartition_scale`, `YoungDiagram.colLen_ofPartition_scale`: the row and
  column lengths of the diagram of `m ν`.
-/

public section

open Finset

namespace YoungDiagram

variable {m n : ℕ}

/-- Multiplying every part by `0` gives the empty partition, whose diagram is empty. -/
@[simp]
theorem ofPartition_scale_zero (ν : n.Partition) : ofPartition (ν.scale 0) = ⊥ :=
  YoungDiagram.ext ((card_eq_zero.1 ((card_ofPartition _).trans (zero_mul n))).trans cells_bot.symm)

/-- **The columns of the diagram of a partition with every part multiplied by `m ≠ 0`**: column `j`
of the diagram of `m ν` is as long as column `j / m` of the diagram of `ν`. -/
theorem colLen_ofPartition_scale (hm : m ≠ 0) (ν : n.Partition) (j : ℕ) :
    (ofPartition (ν.scale m)).colLen j = (ofPartition ν).colLen (j / m) := by
  rw [colLen_ofPartition, colLen_ofPartition, Nat.Partition.parts_scale hm, Multiset.filter_map,
    Multiset.card_map]
  congr 1
  exact Multiset.filter_congr fun x _ ↦ by
    simp [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hm), mul_comm]

/-- **The cells of the diagram of a partition with every part multiplied by `m ≠ 0`**: `(i, j)` is
a cell of the diagram of `m ν` exactly when `(i, j / m)` is a cell of the diagram of `ν`. -/
theorem mem_ofPartition_scale (hm : m ≠ 0) (ν : n.Partition) {i j : ℕ} :
    (i, j) ∈ ofPartition (ν.scale m) ↔ (i, j / m) ∈ ofPartition ν := by
  rw [mem_iff_lt_colLen, mem_iff_lt_colLen, colLen_ofPartition_scale hm]

/-- **The rows of the diagram of a partition with every part multiplied by `m`**: row `i` of the
diagram of `m ν` is `m` times as long as row `i` of the diagram of `ν`. -/
theorem rowLen_ofPartition_scale (m : ℕ) (ν : n.Partition) (i : ℕ) :
    (ofPartition (ν.scale m)).rowLen i = m * (ofPartition ν).rowLen i := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [ofPartition_scale_zero, rowLen_bot, zero_mul]
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_ofPartition_scale hm, mem_iff_lt_rowLen,
    Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hm), mul_comm]

end YoungDiagram
