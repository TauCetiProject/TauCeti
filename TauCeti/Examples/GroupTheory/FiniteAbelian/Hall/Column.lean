/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.Hall.Column
import TauCeti.Combinatorics.Young.Partitions

/-!
# Examples of Hall coefficients with elementary abelian subgroup type

For `m = 0` a vertical strip of `m` cells is empty, and the formula for `G^λ_{λ ∅}(p)` gives `1`.
In `(ZMod p) ^ 2` the formula at `p⁻¹` counts `p (1 + p⁻¹) = p + 1` lines. In
`ZMod (p ^ 2) × ZMod p`, of type `(2, 1)`, there are `p + 1` subgroups of order `p`: `p` of them
have a cyclic quotient, and one has a quotient of type `(1, 1)`. In
`(ZMod (p ^ 2)) ^ 2` no subgroup of type `(1, 1)` has a cyclic quotient.
-/

public section

namespace TauCeti.Examples.HallColumn

open FinAbPGroupClass YoungDiagram Finset

/-- A vertical strip of `0` cells is empty: the hypotheses of `TauCeti.hallCoeff_columnClass` for
`m = 0` hold exactly when `λ = μ`, as the only subgroup of trivial type is the trivial subgroup,
of cotype `λ`. -/
example (A B : FinAbPGroupClass) :
    (ofPartition A.2).IsVerticalStrip (ofPartition B.2) ∧ A.1 = B.1 + 0 ↔ A = B := by
  rw [← hallCoeff_columnClass_pos_iff Nat.prime_two, columnClass_zero,
    hallCoeff_zero_right Nat.one_lt_two]
  split_ifs <;> simp_all

/-- For `m = 0` and `λ = μ` the exponent `n(λ) - n(λ) - 0` vanishes and every Gaussian binomial
coefficient is `[n, 0]_{p⁻¹} = 1`, so the formula counts the trivial subgroup once. -/
example {p : ℕ} (hp : p.Prime) (A : FinAbPGroupClass) :
    (hallCoeff p A A (columnClass 0) : ℚ) = 1 := by
  rw [hallCoeff_columnClass hp (mod_cast hp.ne_zero) (isVerticalStrip_iff.2 fun i ↦ by omega)
    (add_zero _) le_rfl]
  simp

/-- The lines of `(ZMod p) ^ 2` by the formula at `p⁻¹`: `n((1, 1)) - n((1)) - 0 = 1` and
`[2, 1]_{p⁻¹} = 1 + p⁻¹`, so there are `p (1 + p⁻¹) = p + 1` of them. -/
example {p : ℕ} (hp : p.Prime) :
    (hallCoeff p (columnClass 2) (columnClass 1) (columnClass 1) : ℚ) = p + 1 := by
  have h (r : ℕ) : (ofPartition (columnClass r).2).rowLen 0 ≤ 1 := by
    rw [snd_columnClass]
    exact rowLen_ofPartition_ones_le_one _ 0
  rw [hallCoeff_columnClass (N := 1) hp (mod_cast hp.ne_zero)
    (isVerticalStrip_iff_interlacedBy_transpose.2 <| interlacedBy_iff.2 fun j ↦ ?_) (by simp)
    (h 2), sum_cells_fst_eq_sum_range_choose_colLen _ (h 2),
    sum_cells_fst_eq_sum_range_choose_colLen _ (h 1)]
  · simp [← Multiset.coe_replicate, Multiset.filter_singleton, gaussianBinomial_succ_succ, mul_add,
      hp.ne_zero]
  · cases j <;> simp [rowLen_transpose, ← Multiset.coe_replicate, Multiset.filter_singleton]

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
theorem hallCoeff_twoTwo_two_oneOne {p : ℕ} (hp : p.Prime) :
    hallCoeff p ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, .indiscrete 2⟩ (columnClass 2) = 0 := by
  rw [← Nat.le_zero, ← not_lt, hallCoeff_columnClass_pos_iff hp]
  rintro ⟨h, -⟩
  have := (interlacedBy_iff.1 (isVerticalStrip_iff_interlacedBy_transpose.1 h) 0).1
  simp [Multiset.filter_singleton] at this

end TauCeti.Examples.HallColumn
