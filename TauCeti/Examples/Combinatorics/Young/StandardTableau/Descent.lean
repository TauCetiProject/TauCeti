/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Descent
import TauCeti.Data.Multiset.Sort
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MajorIndex

/-!
# Descents of the standard tableaux of small shapes

The descent sets of the standard tableaux of the shapes `(1, 1)`, `(2, 1)`, `(2, 2)` and
`(2, 1) / (1)`, and the descents in a shape with one row, one column or two rows. The labels are
counted from `0`, and `i` is a descent when `i + 1` lies in a row strictly below `i`.

* A single row has no descents, and a single column with `n` cells has the descents `0, …, n - 2`.
* In a shape with two rows, `i` is a descent exactly when `i` lies in the top row and `i + 1` in the
  bottom row.
* The tableaux of shape `(2, 1)` with rows `0 1 / 2` and `0 2 / 1` have the descent sets `{1}` and
  `{0}`. The major-index formula reads `(q + q²) [3]_q = q [3]_q!`.
* The tableaux of shape `(2, 2)` with rows `0 1 / 2 3` and `0 2 / 1 3` have the descent sets `{1}`
  and `{0, 2}`, which are complementary in `{0, 1, 2}`: the two tableaux are transposes of each
  other. The major-index formula reads `(q² + q⁴) [3]_q [2]_q [2]_q = q² [4]_q!`.
* The skew shape `(2, 1) / (1)` has the cells `(0, 1)` and `(1, 0)`. Its two tableaux have the
  descent sets `{0}` and `∅`; in the first one the cell `(1, 0)` labelled `1` is not directly below
  the cell `(0, 1)` labelled `0`.

For each shape the descent sets are given by the sum of an arbitrary function of them over the
standard tableaux, which records them with their multiplicities.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §§7.19 and 7.21.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.2.
-/

public section

open Finset TauCeti.QCrys

namespace TauCeti.Examples

/-- The partition `(2, 2)` of `4`. -/
abbrev partitionTwoTwo : Nat.Partition 4 := ⟨{2, 2}, by simp, by simp⟩

/-- The parts of `(2, 2)` in decreasing order. -/
private theorem sort_parts_twoTwo : partitionTwoTwo.parts.sort (· ≥ ·) = [2, 2] :=
  Multiset.sort_replicate (· ≥ ·) 2 2

/-! ### Shapes with one row, one column or two rows -/

/-- The row `(n)` has no descents. -/
example {n : ℕ} (T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.indiscrete n))) :
    T.descents = ∅ :=
  T.descents_eq_empty_of_colLen_zero_le_one (YoungDiagram.colLen_ofPartition_indiscrete_le_one n)

/-- The column `(1ⁿ)` has the descents `0, …, n - 2`. -/
example {n : ℕ} (T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.ones n))) :
    T.descents = range (n - 1) := by
  rw [T.descents_eq_range_of_rowLen_zero_le_one (YoungDiagram.rowLen_ofPartition_ones_le_one n 0),
    YoungDiagram.card_ofPartition]

/-- In a shape with at most two rows, `i` is a descent exactly when `i` lies in the top row and
`i + 1` in the bottom row. -/
example {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 2) (T : StandardYoungTableau μ) {i : ℕ} :
    i ∈ T.descents ↔
      ∃ c d : ↥μ.cells, (T c : ℕ) = i ∧ (T d : ℕ) = i + 1 ∧ c.val.1 = 0 ∧ d.val.1 = 1 := by
  rw [StandardYoungTableau.mem_descents_iff_exists_cells]
  refine exists₂_congr fun c d => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hd : d.val.1 < μ.colLen d.val.2 :=
    YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp d.property)
  have := μ.colLen_anti 0 d.val.2 (Nat.zero_le _)
  omega

/-! ### The shapes `(1, 1)`, `(2, 1)` and `(2, 2)` -/

/-- The one standard tableau of shape `(1, 1)` has the descent set `{0}`. -/
theorem sum_descents_oneOne {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    ∑ T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.ones 2)), f T.descents =
      f {0} := by
  have hw (i : ℕ) : [0, 1].count i =
      (YoungDiagram.ofPartition (Nat.Partition.ones 2)).rowLen i := by
    rw [YoungDiagram.rowLen_ofPartition_ones]
    rcases i with _ | _ | i <;> simp
  have hwords : ({r ∈ [0, 1].permutations'.toFinset | r.IsLatticeWord} : Finset (List ℕ)) =
      {[0, 1]} := by decide
  rw [StandardYoungTableau.sum_descents_eq_sum_isLatticeWord hw, hwords, sum_singleton]
  exact congrArg f (by decide)

/-- **The two standard tableaux of shape `(2, 1)`** have the descent sets `{1}` and `{0}`: they are
the tableaux with rows `0 1 / 2` and `0 2 / 1`, with the row words `0 0 1` and `0 1 0`. -/
theorem sum_descents_twoOne {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    ∑ T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)),
      f T.descents = f {1} + f {0} := by
  have hw (i : ℕ) : [0, 0, 1].count i =
      (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)).rowLen i := by
    rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.sort_parts_singletonSecondRow]
    rcases i with _ | _ | i <;> simp
  have hwords : ({r ∈ [0, 0, 1].permutations'.toFinset | r.IsLatticeWord} : Finset (List ℕ)) =
      {[0, 0, 1], [0, 1, 0]} := by decide
  rw [StandardYoungTableau.sum_descents_eq_sum_isLatticeWord hw, hwords, sum_pair (by decide)]
  exact congrArg₂ (fun D E => f D + f E) (by decide) (by decide)

/-- **The two standard tableaux of shape `(2, 2)`** have the descent sets `{1}` and `{0, 2}`: they
are the tableaux with rows `0 1 / 2 3` and `0 2 / 1 3`, with the row words `0 0 1 1` and
`0 1 0 1`. -/
theorem sum_descents_twoTwo {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    ∑ T : StandardYoungTableau (YoungDiagram.ofPartition partitionTwoTwo), f T.descents =
      f {1} + f {0, 2} := by
  have hw (i : ℕ) : [0, 0, 1, 1].count i =
      (YoungDiagram.ofPartition partitionTwoTwo).rowLen i := by
    rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoTwo]
    rcases i with _ | _ | i <;> simp
  have hwords : ({r ∈ [0, 0, 1, 1].permutations'.toFinset | r.IsLatticeWord} :
      Finset (List ℕ)) = {[0, 0, 1, 1], [0, 1, 0, 1]} := by decide
  rw [StandardYoungTableau.sum_descents_eq_sum_isLatticeWord hw, hwords, sum_pair (by decide)]
  exact congrArg₂ (fun D E => f D + f E) (by decide) (by decide)

/-- The transpose of the standard tableau of shape `(2, 2)` with the descent set `{1}` has the
descent set `{0, 2}`. -/
example {T : StandardYoungTableau (YoungDiagram.ofPartition partitionTwoTwo)}
    (hT : T.descents = {1}) : T.transpose.descents = {0, 2} := by
  rw [T.descents_transpose, hT, YoungDiagram.card_ofPartition]
  decide

/-! ### The major-index formula for `(2, 1)` and `(2, 2)` -/

section MajorIndex

variable {A : Type*} [CommSemiring A] (q : A)

/-- The two standard tableaux of shape `(2, 1)` have the major indices `2` and `1`. -/
theorem sum_pow_majorIndex_twoOne :
    ∑ T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)),
      q ^ T.majorIndex = q ^ 2 + q := by
  simp only [StandardYoungTableau.majorIndex_eq_maj]
  rw [sum_descents_twoOne fun D => q ^ maj D]
  simp [maj_def]

/-- The two standard tableaux of shape `(2, 2)` have the major indices `2` and `1 + 3 = 4`. -/
theorem sum_pow_majorIndex_twoTwo :
    ∑ T : StandardYoungTableau (YoungDiagram.ofPartition partitionTwoTwo),
      q ^ T.majorIndex = q ^ 2 + q ^ 4 := by
  simp only [StandardYoungTableau.majorIndex_eq_maj]
  rw [sum_descents_twoTwo fun D => q ^ maj D]
  simp [maj_def]

/-- **The major-index formula for `(2, 1)`**, with the hook lengths `3`, `1`, `1`:
`(q² + q) [3]_q = q [3]_q!`. -/
example : (q ^ 2 + q) * qInteger q 3 = q * qFactorial q 3 := by
  have hcells : (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)).cells =
      {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
      Nat.Partition.sort_parts_singletonSecondRow]
    rcases i with _ | _ | i <;> simp
    omega
  have hsort : (2 ::ₘ {1} : Multiset ℕ).sort (· ≥ ·) = [2, 1] := by
    simpa using Nat.Partition.sort_parts_singletonSecondRow 1
  have h := YoungDiagram.sum_pow_majorIndex_mul_prod_hookLength
    (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)) q
  rw [sum_pow_majorIndex_twoOne, hcells, YoungDiagram.card_ofPartition] at h
  simpa [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    hsort, Multiset.filter_singleton, qInteger_eq_sum q 1] using h

/-- **The major-index formula for `(2, 2)`**, with the hook lengths `3`, `2`, `2`, `1`:
`(q² + q⁴) [3]_q [2]_q [2]_q = q² [4]_q!`. -/
example : (q ^ 2 + q ^ 4) * (qInteger q 3 * (qInteger q 2 * qInteger q 2)) =
    q ^ 2 * qFactorial q 4 := by
  have hcells : (YoungDiagram.ofPartition partitionTwoTwo).cells =
      {(0, 0), (0, 1), (1, 0), (1, 1)} := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
      sort_parts_twoTwo]
    rcases i with _ | _ | i <;> simp <;> omega
  have hsort : (2 ::ₘ {2} : Multiset ℕ).sort (· ≥ ·) = [2, 2] := sort_parts_twoTwo
  have h := YoungDiagram.sum_pow_majorIndex_mul_prod_hookLength
    (YoungDiagram.ofPartition partitionTwoTwo) q
  rw [sum_pow_majorIndex_twoTwo, hcells, YoungDiagram.card_ofPartition] at h
  simpa [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    hsort, Multiset.filter_singleton, qInteger_eq_sum q 1] using h

end MajorIndex

/-! ### The skew shape `(2, 1) / (1)` -/

/-- The Young diagram of `(1)`, with the single cell `(0, 0)`. -/
abbrev diagramOne : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)

/-- The Young diagram of `(2, 1)`, with the cells `(0, 0)`, `(0, 1)` and `(1, 0)`. -/
abbrev diagramTwoOne : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)

/-- The standard tableau of shape `(2, 1) / (1)` with `0` at `(0, 1)` and `1` at `(1, 0)`: the label
of a cell is its row. -/
def skewTableauRow : SkewStandardYoungTableau diagramOne diagramTwoOne where
  le := YoungDiagram.cells_subset_iff.mp (by decide)
  labeling :=
    { toFun := fun c => ⟨c.val.1, by revert c; decide⟩
      invFun := fun k => if k.val = 0 then ⟨(0, 1), by decide⟩ else ⟨(1, 0), by decide⟩
      left_inv := by decide
      right_inv := by decide }
  row_strict' := by decide
  col_strict' := by decide

/-- The standard tableau of shape `(2, 1) / (1)` with `0` at `(1, 0)` and `1` at `(0, 1)`: the label
of a cell is its column. -/
def skewTableauCol : SkewStandardYoungTableau diagramOne diagramTwoOne where
  le := YoungDiagram.cells_subset_iff.mp (by decide)
  labeling :=
    { toFun := fun c => ⟨c.val.2, by revert c; decide⟩
      invFun := fun k => if k.val = 0 then ⟨(1, 0), by decide⟩ else ⟨(0, 1), by decide⟩
      left_inv := by decide
      right_inv := by decide }
  row_strict' := by decide
  col_strict' := by decide

/-- The label `0` is a descent when `0` lies at `(0, 1)` and `1` at `(1, 0)`, although the two cells
are not in one column. -/
theorem descents_skewTableauRow : skewTableauRow.descents = {0} := by
  refine subset_antisymm skewTableauRow.descents_subset_range (singleton_subset_iff.mpr ?_)
  rw [SkewStandardYoungTableau.mem_descents_iff_exists_cells]
  decide

/-- There is no descent when `0` lies at `(1, 0)` and `1` at `(0, 1)`. -/
theorem descents_skewTableauCol : skewTableauCol.descents = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => ?_
  obtain rfl : i = 0 := mem_singleton.mp (skewTableauCol.descents_subset_range hi)
  rw [SkewStandardYoungTableau.mem_descents_iff_exists_cells] at hi
  revert hi
  decide

/-- The standard tableaux of shape `(2, 1) / (1)` are the two above. -/
theorem univ_skewStandardYoungTableau_twoOne_one [DecidableEq
    (SkewStandardYoungTableau diagramOne diagramTwoOne)] :
    (univ : Finset (SkewStandardYoungTableau diagramOne diagramTwoOne)) =
      {skewTableauRow, skewTableauCol} := by
  refine (eq_univ_of_forall fun T => ?_).symm
  let a : ↥(diagramTwoOne.cells \ diagramOne.cells) := ⟨(0, 1), by decide⟩
  let b : ↥(diagramTwoOne.cells \ diagramOne.cells) := ⟨(1, 0), by decide⟩
  have hcells : ∀ c, c = a ∨ c = b := by decide
  have hcard : diagramTwoOne.card - diagramOne.card = 2 := by decide
  -- the labels of the two cells are distinct and less than `2`
  have hne : (T a : ℕ) ≠ T b := fun h =>
    absurd (T.bijective.injective (Fin.ext h)) (by decide)
  have ha := (T a).isLt
  have hb := (T b).isLt
  have hrow : (skewTableauRow a : ℕ) = 0 ∧ (skewTableauRow b : ℕ) = 1 := by decide
  have hcol : (skewTableauCol a : ℕ) = 1 ∧ (skewTableauCol b : ℕ) = 0 := by decide
  rw [mem_insert, mem_singleton]
  by_cases h : (T a : ℕ) = 0
  · refine Or.inl (SkewStandardYoungTableau.ext fun c => Fin.ext ?_)
    rcases hcells c with rfl | rfl <;> omega
  · refine Or.inr (SkewStandardYoungTableau.ext fun c => Fin.ext ?_)
    rcases hcells c with rfl | rfl <;> omega

/-- **The two standard tableaux of shape `(2, 1) / (1)`** have the descent sets `{0}` and `∅`. -/
theorem sum_descents_twoOne_skew_one {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    ∑ T : SkewStandardYoungTableau diagramOne diagramTwoOne, f T.descents = f {0} + f ∅ := by
  classical
  have hne : skewTableauRow ≠ skewTableauCol := fun h => by
    have := congrArg SkewStandardYoungTableau.descents h
    simp [descents_skewTableauRow, descents_skewTableauCol] at this
  rw [univ_skewStandardYoungTableau_twoOne_one, sum_pair hne, descents_skewTableauRow,
    descents_skewTableauCol]

end TauCeti.Examples
