/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Reverse

/-!
# Young blocks acting by zero in the signed checked representation

In the signed checked representation on words in letters `ι`, a generator `T_i` acts on a word
with equal letters `b` at the strands `i` and `i + 1` by `q` if `b` is positive and by `-q⁻¹` if
`b` is negative. Over a field in which the Hecke algebra on `n` strands splits
(`[d]_Q ≠ 0` for `0 < d ≤ n`, `Q = q ^ 2`), this bounds the shapes whose Young blocks can act
nontrivially.

The path idempotent `e_t` of a standard tableau `t` absorbs `T_i` into `-q⁻¹` when the labels `i`
and `i + 1` lie in one column of `t`, and into `q` when they lie in one row. The
column-superstandard tableau of a shape with more rows than letters has its first
`Fintype.card ι + 1` labels in its first column, so if every letter is positive its path
idempotent acts by zero (`TauCeti.TypeAHeckeAlgebra.signedChecked_eq_zero_of_card_le`). The other
path idempotents of that shape lie in the two-sided ideal it generates, so the central Young
idempotent `z_μ` (`TauCeti.TypeAHeckeAlgebra.seminormalCentralIdempotent`) acts by zero. The
statement for negative letters and columns uses the row-superstandard tableau.

## Main results

All in the namespace `TauCeti.TypeAHeckeAlgebra`:

* `signedChecked_seminormalCentralIdempotent_eq_zero_of_card_lt_colLen`:
  on positive letters, the central Young idempotent of a shape with more rows than letters acts
  by zero.
* `signedChecked_seminormalCentralIdempotent_eq_zero_of_card_lt_rowLen`:
  on negative letters, the central Young idempotent of a shape with more columns than letters
  acts by zero.

## References

* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7, for the atomic models.
-/

public section

open Finsupp

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau StandardYoungTableau

/-! ### Young blocks acting by zero on the atomic models -/

section Block

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
  {ι : Type*} [LinearOrder ι] [Fintype ι] (pos : ι → Prop) [DecidablePred pos]

omit [Fintype ι] in
include hn in
/-- If some path idempotent of the shape `μ` acts by zero in the signed checked representation,
then so does the central Young idempotent of `μ`. -/
private theorem signedChecked_seminormalCentralIdempotent_eq_zero {μ : n.Partition}
    (t : StandardYoungTableau (YoungDiagram.ofPartition μ))
    (ht : signedChecked pos q (seminormalPathIdempotent hn ⟨μ, t⟩) = 0) :
    signedChecked pos q (seminormalCentralIdempotent hn μ) = 0 := by
  rw [← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent, map_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  obtain ⟨a, b, hab⟩ := exists_mul_seminormalPathIdempotent_mul_eq hn
    (t := ⟨μ, t⟩) (u := ⟨μ, u⟩) rfl
  rw [← hab, map_mul, map_mul, ht, mul_zero, zero_mul]

/-- **Positive letters see at most as many rows as letters.** If every letter is positive,
the central Young idempotent of a partition with more rows than letters acts by
zero in the signed checked representation. -/
theorem signedChecked_seminormalCentralIdempotent_eq_zero_of_card_lt_colLen
    (hpos : ∀ b, pos b) {μ : n.Partition}
    (hμ : Fintype.card ι < (YoungDiagram.ofPartition μ).colLen 0) :
    signedChecked pos q (seminormalCentralIdempotent hn μ) = 0 := by
  have hcard := hμ.trans_le (YoungDiagram.colLen_le_card _ 0)
  rw [YoungDiagram.card_ofPartition] at hcard
  refine signedChecked_seminormalCentralIdempotent_eq_zero hn pos
    (StandardYoungTableau.colSuperstandard _) (signedChecked_eq_zero_of_card_le pos (a := -↑q⁻¹)
      hcard le_rfl (fun l hl ↦ ?_) fun b ↦ mem_nonZeroDivisors_of_ne_zero ?_)
  · refine seminormalPathIdempotent_mul_T_of_mem_levelParabolicSet_colIndex hn _ ?_
    rw [mem_levelParabolicSet_iff_mk,
      colIndex_colSuperstandard_eq_zero _ (by simp only [Fin.val_cast]; omega),
      colIndex_colSuperstandard_eq_zero _ (by simp only [Fin.val_cast]; omega)]
  · have hposCard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨b⟩
    have hq := val_add_val_inv_ne_zero_of_additiveContent_two_ne_zero
      (hn 2 (by norm_num) (by omega))
    rw [ite_eq_left (hpos b)]
    intro h
    exact hq (by linear_combination -h)

/-- **Negative letters see at most as many columns as letters.** If every letter is negative,
the central Young idempotent of a partition with more columns than letters acts by
zero in the signed checked representation. -/
theorem signedChecked_seminormalCentralIdempotent_eq_zero_of_card_lt_rowLen
    (hneg : ∀ b, ¬pos b) {μ : n.Partition}
    (hμ : Fintype.card ι < (YoungDiagram.ofPartition μ).rowLen 0) :
    signedChecked pos q (seminormalCentralIdempotent hn μ) = 0 := by
  have hcard := hμ.trans_le (YoungDiagram.rowLen_le_card _ 0)
  rw [YoungDiagram.card_ofPartition] at hcard
  refine signedChecked_seminormalCentralIdempotent_eq_zero hn pos
    (StandardYoungTableau.rowSuperstandard _) (signedChecked_eq_zero_of_card_le pos (a := (q : K))
      hcard le_rfl (fun l hl ↦ ?_) fun b ↦ mem_nonZeroDivisors_of_ne_zero ?_)
  · refine seminormalPathIdempotent_mul_T_of_mem_levelParabolicSet_rowIndex hn _ ?_
    rw [mem_levelParabolicSet_iff_mk,
      rowIndex_rowSuperstandard_eq_zero _ (by simp only [Fin.val_cast]; omega),
      rowIndex_rowSuperstandard_eq_zero _ (by simp only [Fin.val_cast]; omega)]
  · have hposCard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨b⟩
    have hq := val_add_val_inv_ne_zero_of_additiveContent_two_ne_zero
      (hn 2 (by norm_num) (by omega))
    rw [ite_eq_right (hneg b), sub_neg_eq_add]
    exact hq

end Block

end TauCeti.TypeAHeckeAlgebra
