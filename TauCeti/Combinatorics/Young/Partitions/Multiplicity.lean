/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Partitions

/-!
# Rows of a given length in the diagram of a partition

The rows of the Young diagram of a partition `ν` are its parts in decreasing order, so the rows of
a given length `a > 0` form a block of consecutive rows, one for each part of `ν` equal to `a`.
The block starts at row `colLen a`, the number of parts larger than `a`, and ends before row
`colLen (a - 1)`, the number of parts at least `a`. This turns a condition on the multiplicity
of a part, such as the `p`-regularity of a partition (no part occurs `p` or more times), into a
condition on consecutive rows of its diagram.

## Main results

* `YoungDiagram.colLen_ofPartition_sub_one`: the parts at least `a` are those larger than `a`
  together with those equal to `a`.
* `YoungDiagram.rowLen_ofPartition_colLen_add`: the rows `colLen a + j` with `j` less than the
  multiplicity of `a` have length `a`.
-/

public section

namespace YoungDiagram

variable {n a : ℕ}

/-- **Columns `a - 1` and `a` of the diagram of a partition differ by the multiplicity of `a`**:
column `a - 1` has a cell in each row of length at least `a`, and column `a` in each row of length
larger than `a`. For `a = 0` both sides are the length of column `0`, as no part is `0`. -/
theorem colLen_ofPartition_sub_one (ν : n.Partition) :
    (ofPartition ν).colLen (a - 1) = (ofPartition ν).colLen a + ν.parts.count a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Multiset.count_eq_zero.mpr fun h ↦ (ν.parts_pos h).ne' rfl, Nat.zero_sub, add_zero]
  rw [colLen_ofPartition, colLen_ofPartition]
  induction ν.parts using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.count_cons]
    split_ifs <;> simp <;> omega

/-- **The rows of a given length are consecutive**: in the diagram of a partition `ν`, the row
`colLen a + j` has length `a` whenever `j` is less than the number of parts of `ν` equal to `a`. -/
theorem rowLen_ofPartition_colLen_add (ν : n.Partition) {j : ℕ} (hj : j < ν.parts.count a) :
    (ofPartition ν).rowLen ((ofPartition ν).colLen a + j) = a := by
  have ha : 0 < a := ν.parts_pos (Multiset.count_pos.mp (by omega))
  refine le_antisymm (not_lt.mp fun h ↦ ?_) ?_
  · -- The cell in column `a` of that row would lie below the bottom of column `a`.
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)
    omega
  · -- The cell in column `a - 1` of that row lies above the bottom of column `a - 1`.
    have hlt : (ofPartition ν).colLen a + j < (ofPartition ν).colLen (a - 1) := by
      rw [colLen_ofPartition_sub_one]
      omega
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt)
    omega

end YoungDiagram
