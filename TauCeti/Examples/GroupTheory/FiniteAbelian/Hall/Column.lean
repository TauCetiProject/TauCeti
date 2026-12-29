/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Young.Partitions
import TauCeti.GroupTheory.FiniteAbelian.Hall.Column

/-!
# Examples of Hall coefficients with elementary abelian subgroup type

In `(ZMod p) ^ t` the subgroups of type `(1^r)` and cotype `(1^(t-r))` are the `r`-dimensional
subspaces, `[t, r]_p` in number. In `ZMod (p ^ 2) × ZMod p`, of type `(2, 1)`, there are `p + 1`
subgroups of order `p`: `p` of them have a cyclic quotient, and one has a quotient of type `(1, 1)`.
In `(ZMod (p ^ 2)) ^ 2` no subgroup of type `(1, 1)` has a cyclic quotient.
-/

public section

open TauCeti FinAbPGroupClass YoungDiagram Finset

/-- The subgroups of type `(1^r)` and cotype `(1^s)` in `(ZMod p) ^ (s + r)` are the
`r`-dimensional subspaces. -/
example {p : ℕ} (hp : p.Prime) (s r : ℕ) :
    hallCoeff p (columnClass (s + r)) (columnClass s) (columnClass r) =
      gaussianBinomial p (s + r) r := by
  rw [hallCoeff_columnClass_eq_prod (N := 1) hp
    (isVerticalStrip_iff_interlacedBy_transpose.2 <| interlacedBy_iff.2 fun j ↦ ?_) (by simp)
    (by simpa using rowLen_ofPartition_ones_le_one (s + r) 0)]
  · simp [← Multiset.coe_replicate, List.filter_replicate]
  · cases j <;> simp [rowLen_transpose, ← Multiset.coe_replicate]

/-- In the group of type `(2, 1)` there are `p` subgroups of order `p` with cyclic quotient. The
exponent of `p` is `n((2, 1)) - n((2)) - 0 = 1`, and both Gaussian binomials are `1`. -/
example {p : ℕ} (hp : p.Prime) :
    (hallCoeff p ⟨3, ⟨{2, 1}, by simp, rfl⟩⟩ ⟨2, ⟨{2}, by simp, rfl⟩⟩ (columnClass 1) : ℚ) = p := by
  rw [hallCoeff_columnClass (N := 2) hp (mod_cast hp.ne_zero)
    (isVerticalStrip_iff_interlacedBy_transpose.2 <| interlacedBy_iff.2 fun j ↦ ?_) rfl
    (by rw [rowLen_zero_ofPartition]; simp),
    sum_cells_fst_eq_sum_range_choose_colLen (N := 2) _ (by rw [rowLen_zero_ofPartition]; simp),
    sum_cells_fst_eq_sum_range_choose_colLen (N := 2) _ (by rw [rowLen_zero_ofPartition]; simp)]
  · simp [prod_range_succ, sum_range_succ, Multiset.filter_singleton, Multiset.filter_cons]
  · rcases j with _ | _ | j <;> simp [rowLen_transpose, Multiset.filter_singleton]

/-- In the group of type `(2, 1)` there is one subgroup of order `p` with quotient of type
`(1, 1)`. -/
example {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨3, ⟨{2, 1}, by simp, rfl⟩⟩ (columnClass 2) (columnClass 1) = 1 := by
  rw [hallCoeff_columnClass_eq_prod (N := 2) hp
    (isVerticalStrip_iff_interlacedBy_transpose.2 <| interlacedBy_iff.2 fun j ↦ ?_) (by simp)
    (by rw [rowLen_zero_ofPartition]; simp)]
  · simp [prod_range_succ, Multiset.filter_singleton, Multiset.filter_cons]
  · rcases j with _ | _ | j <;> simp [rowLen_transpose, Multiset.filter_singleton]

/-- In the group of type `(2, 2)` no subgroup of type `(1, 1)` has a cyclic quotient: `(2, 2) / (2)`
has two cells in its second row, so it is not a vertical strip. -/
example {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, ⟨{2}, by simp, rfl⟩⟩ (columnClass 2) = 0 := by
  rw [← Nat.le_zero, ← not_lt, hallCoeff_columnClass_pos_iff hp]
  rintro ⟨h, -⟩
  have := (interlacedBy_iff.1 (isVerticalStrip_iff_interlacedBy_transpose.1 h) 0).1
  simp [Multiset.filter_singleton] at this
