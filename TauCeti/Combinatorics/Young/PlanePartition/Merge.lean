/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Frobenius.OfCoordinates
public import TauCeti.Combinatorics.Young.PlanePartition.Basic
public import TauCeti.Combinatorics.Young.ReverseTableau
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Data.Nat.Count

/-!
# Plane partitions as pairs of reverse semistandard tableaux

Two reverse semistandard tableaux `P` and `Q` of the same shape `ν` merge into a plane partition.
Column `c` of `P` and column `c` of `Q` are strictly decreasing sequences of the same length, so
they are the arm lengths and the leg lengths of the diagonal cells of a unique Young diagram. The
entry of the merge at `(i, s)` is the number of columns `c` whose diagram contains the cell
`(i, s)`: for `i ≤ s` this says that `(i, c) ∈ ν` and `s - i ≤ P i c`, and for `s ≤ i` that
`(s, c) ∈ ν` and `i - s ≤ Q s c`.

Every plane partition is the merge of a unique pair of tableaux of a common shape `ν`, whose row
lengths are the diagonal entries. The numbers of rows and columns, the trace and the size of the
merge are read off `ν`, `P` and `Q`, so the generating functions of plane partitions follow from
those of pairs of tableaux.

## Main definitions

* `TauCeti.ReverseSSYT.mergeColumn`: the Young diagram whose Frobenius coordinates are the entries
  of a column of the two tableaux.
* `TauCeti.ReverseSSYT.merge`: the merge of two reverse semistandard tableaux of the same shape.
* `TauCeti.ReverseSSYT.mergeEquiv`: the merge as an equivalence between the pairs of reverse
  semistandard tableaux of a common shape and the plane partitions.
* `TauCeti.BoundedReverseSSYT.mergeEquiv`: its restriction to tableaux with bounded entries and
  plane partitions with bounded numbers of rows and columns.
* `TauCeti.BoundedReverseSSYT.mergeEquivOfTrace`: its restriction to the shapes of the partitions
  of `k` and the plane partitions of trace `k`.

## Main results

* `TauCeti.ReverseSSYT.lt_merge_add_right_iff`, `TauCeti.ReverseSSYT.lt_merge_add_left_iff`: the
  entries of the merge on and to the right of the diagonal in terms of `P`, and on and below the
  diagonal in terms of `Q`.
* `TauCeti.ReverseSSYT.trace_merge`, `TauCeti.ReverseSSYT.size_merge`: the trace is `|ν|` and the
  size is `|P| + |Q| + |ν|`.
* `TauCeti.ReverseSSYT.numRows_merge`, `TauCeti.ReverseSSYT.numCols_merge`: for nonempty `ν` there
  are `Q 0 0 + 1` rows and `P 0 0 + 1` columns.
* `TauCeti.ReverseSSYT.transpose_merge`, `TauCeti.ReverseSSYT.isSymmetric_merge`: exchanging `P`
  and `Q` transposes the merge, which is symmetric if and only if `P = Q`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.20, pp. 366–368. The merge is his
  `π'(P, Q)`, and the formulas for its statistics are his (7.98). His tableaux have positive
  entries, and are those of this file with every entry increased by one.
* E. A. Bender and D. E. Knuth, *Enumeration of plane partitions*, J. Combin. Theory Ser. A 13
  (1972), 40–54.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0, file
  `EnumerativeCombinatorics/PlanePartition/ReverseTableauPair.lean`. The merged columns are the
  columns of its `piPQ`. The formula for the entries is its `piPrime_eq_card_filter`, and the proof
  of bijectivity follows its `piPrime_bijOn`, with the tableaux of a given plane partition as in its
  `hookTableau`. The statistics correspond to its `size_eq_of_toFinsupp_eq_piPrime`,
  `toFinsupp_diag_eq_of_toFinsupp_eq_piPrime`, `trace_eq_of_toFinsupp_eq_piPrime`,
  `numRows_eq_of_toFinsupp_eq_piPrime`, `numCols_eq_of_toFinsupp_eq_piPrime` and
  `isSymmetric_iff_of_toFinsupp_eq_piPrime`.
-/

public section

open Finset

namespace TauCeti

namespace ReverseSSYT

variable {ν : YoungDiagram} (P Q : ReverseSSYT ν) {i j s t c : ℕ}

/-! ### The merged columns -/

/-- **The Young diagram merging column `c` of two reverse semistandard tableaux** `P` and `Q` of the
same shape: its Frobenius coordinates are the pairs `(P r c, Q r c)` of entries of that column. -/
def mergeColumn (c : ℕ) : YoungDiagram :=
  .ofFrobeniusCoordinates (List.ofFn fun r : Fin (ν.colLen c) => (P r c, Q r c))
    (by
      rw [List.map_ofFn, List.sortedGT_ofFn_iff]
      exact fun _ r h => P.col_strict h (YoungDiagram.mem_iff_lt_colLen.2 r.isLt))
    (by
      rw [List.map_ofFn, List.sortedGT_ofFn_iff]
      exact fun _ r h => Q.col_strict h (YoungDiagram.mem_iff_lt_colLen.2 r.isLt))

@[simp]
theorem frobeniusCoordinates_mergeColumn (c : ℕ) : (P.mergeColumn Q c).frobeniusCoordinates =
    List.ofFn fun r : Fin (ν.colLen c) => (P r c, Q r c) :=
  YoungDiagram.frobeniusCoordinates_ofFrobeniusCoordinates

/-- The cells of the merged column `c` on or above the diagonal are given by the entries of `P`,
those on or below the diagonal by the entries of `Q`. -/
theorem mk_mem_mergeColumn : (i, s) ∈ P.mergeColumn Q c ↔
    (i, c) ∈ ν ∧ i ≤ s ∧ s - i ≤ P i c ∨ (s, c) ∈ ν ∧ s ≤ i ∧ i - s ≤ Q s c := by
  rw [mergeColumn, YoungDiagram.mem_ofFrobeniusCoordinates]
  simp only [List.length_ofFn, List.getElem_ofFn, exists_prop, YoungDiagram.mem_iff_lt_colLen]
  grind

/-- The merged columns decrease from left to right. -/
theorem antitone_mergeColumn : Antitone (P.mergeColumn Q) := fun c c' hc ⟨i, s⟩ h => by
  rw [mk_mem_mergeColumn] at h ⊢
  exact h.imp (fun h => ⟨ν.up_left_mem le_rfl hc h.1, h.2.1, h.2.2.trans (P.row_weak hc h.1)⟩)
    fun h => ⟨ν.up_left_mem le_rfl hc h.1, h.2.1, h.2.2.trans (Q.row_weak hc h.1)⟩

@[simp]
theorem transpose_mergeColumn (c : ℕ) :
    (P.mergeColumn Q c).transpose = Q.mergeColumn P c := by
  ext ⟨i, s⟩
  simp [mk_mem_mergeColumn, or_comm]

/-- The number of cells of a merged column. -/
@[simp]
theorem card_mergeColumn (c : ℕ) :
    (P.mergeColumn Q c).card = ∑ r ∈ range (ν.colLen c), (P r c + Q r c + 1) := by
  simp [mergeColumn, List.sum_ofFn, sum_range]

/-! ### The merge -/

/-- **The merge of two reverse semistandard tableaux** `P` and `Q` of the same shape `ν`. Its entry
at `(i, s)` is the number of merged columns containing the cell `(i, s)`, that is, the number of
columns `c` such that `(i, c) ∈ ν`, `i ≤ s` and `s - i ≤ P i c`, or `(s, c) ∈ ν`, `s ≤ i` and
`i - s ≤ Q s c`. -/
noncomputable def merge : PlanePartition where
  entries := ∑ c ∈ range (ν.rowLen 0), (PlanePartition.ofYoungDiagram (P.mergeColumn Q c)).entries
  antitone_entries x y h := by
    simp only [_root_.sum_apply, PlanePartition.coe_entries]
    exact sum_le_sum fun c _ => (PlanePartition.ofYoungDiagram (P.mergeColumn Q c)).antitone h

/-- The entries of the merge count the merged columns. -/
theorem merge_apply (x : ℕ × ℕ) :
    P.merge Q x = #{c ∈ range (ν.rowLen 0) | x ∈ P.mergeColumn Q c} :=
  (congrFun (PlanePartition.coe_mk _ _) x).trans (by simp)

/-- The entries of the merge in terms of the entries of the two tableaux. -/
theorem merge_apply_mk (i s : ℕ) : P.merge Q (i, s) =
    #{c ∈ range (ν.rowLen 0) | (i, c) ∈ ν ∧ i ≤ s ∧ s - i ≤ P i c ∨
      (s, c) ∈ ν ∧ s ≤ i ∧ i - s ≤ Q s c} := by
  simp only [merge_apply, mk_mem_mergeColumn]

variable {P Q}

/-- The columns counted by an entry of the merge are the first ones, so the entry exceeds `c` if and
only if it counts the column `c`. -/
theorem lt_merge_iff : c < P.merge Q (i, s) ↔
    (i, c) ∈ ν ∧ i ≤ s ∧ s - i ≤ P i c ∨ (s, c) ∈ ν ∧ s ≤ i ∧ i - s ≤ Q s c := by
  have hanti : Antitone fun c => (i, s) ∈ P.mergeColumn Q c := fun _ _ hc h =>
    P.antitone_mergeColumn Q hc h
  rw [merge_apply, ← Nat.count_eq_card_filter_range, Nat.lt_count_iff_of_antitone hanti,
    mk_mem_mergeColumn, and_iff_right_iff_imp]
  rintro (h | h) <;> exact YoungDiagram.snd_lt_of_rowLen_zero_le_of_mem le_rfl h.1

/-- The entry of the merge `t` places to the right of the diagonal in row `i` exceeds `c` if and
only if `(i, c) ∈ ν` and `t ≤ P i c`. In particular it depends only on the first tableau. -/
theorem lt_merge_add_right_iff : c < P.merge Q (i, i + t) ↔ (i, c) ∈ ν ∧ t ≤ P i c := by
  rw [lt_merge_iff]
  grind

/-- The entry of the merge `t` places below the diagonal in column `i` exceeds `c` if and only if
`(i, c) ∈ ν` and `t ≤ Q i c`. In particular it depends only on the second tableau. -/
theorem lt_merge_add_left_iff : c < P.merge Q (i + t, i) ↔ (i, c) ∈ ν ∧ t ≤ Q i c := by
  rw [lt_merge_iff]
  grind

variable (P Q)

/-- **Exchanging the two tableaux transposes the merge.** -/
@[simp]
theorem transpose_merge : (P.merge Q).transpose = Q.merge P :=
  PlanePartition.ext fun i s => eq_of_forall_lt_iff fun c => by
    rw [PlanePartition.transpose_apply, Prod.swap_prod_mk, lt_merge_iff, lt_merge_iff, or_comm]

/-! ### Statistics of the merge -/

/-- **The diagonal entries of the merge** are the row lengths of the common shape. -/
@[simp]
theorem merge_apply_diag (i : ℕ) : P.merge Q (i, i) = ν.rowLen i :=
  eq_of_forall_lt_iff fun c => by
    simpa [YoungDiagram.mem_iff_lt_rowLen] using lt_merge_add_right_iff (P := P) (Q := Q) (t := 0)

/-- The largest part of the merge is the number of columns of the common shape. -/
@[simp]
theorem maxPart_merge : (P.merge Q).maxPart = ν.rowLen 0 := by
  rw [← PlanePartition.apply_zero_zero, merge_apply_diag]

/-- **The trace of the merge** is the number of cells of the common shape. -/
@[simp]
theorem trace_merge : (P.merge Q).trace = ν.card := by
  rw [PlanePartition.trace_eq_sum_range (r := ν.colLen 0),
    YoungDiagram.card_eq_sum_range_rowLen ν le_rfl]
  · simp only [merge_apply_diag]
  · rw [merge_apply_diag, YoungDiagram.rowLen_eq_zero_iff]

variable {P Q}

/-- Row `r` of the merge is nonzero if and only if the shape is nonempty and `r ≤ Q 0 0`. -/
theorem lt_numRows_merge_iff {r : ℕ} :
    r < (P.merge Q).numRows ↔ (0, 0) ∈ ν ∧ r ≤ Q 0 0 := by
  rw [PlanePartition.lt_numRows_iff, ← Nat.pos_iff_ne_zero, ← lt_merge_add_left_iff (P := P),
    Nat.zero_add]

/-- Column `r` of the merge is nonzero if and only if the shape is nonempty and `r ≤ P 0 0`. -/
theorem lt_numCols_merge_iff {r : ℕ} :
    r < (P.merge Q).numCols ↔ (0, 0) ∈ ν ∧ r ≤ P 0 0 := by
  rw [← PlanePartition.numRows_transpose, transpose_merge, lt_numRows_merge_iff]

/-- The merge has at most `r` rows if and only if the entries of the second tableau are smaller than
`r`. -/
theorem numRows_merge_le_iff {r : ℕ} :
    (P.merge Q).numRows ≤ r ↔ ∀ i j, (i, j) ∈ ν → Q i j < r := by
  rw [← not_lt, lt_numRows_merge_iff, not_and, not_le]
  exact ⟨fun h i j hm => (Q.entry_le_entry_zero_zero i j).trans_lt
    (h (ν.up_left_mem i.zero_le j.zero_le hm)), fun h => h 0 0⟩

/-- The merge has at most `r` columns if and only if the entries of the first tableau are smaller
than `r`. -/
theorem numCols_merge_le_iff {r : ℕ} :
    (P.merge Q).numCols ≤ r ↔ ∀ i j, (i, j) ∈ ν → P i j < r := by
  rw [← PlanePartition.numRows_transpose, transpose_merge, numRows_merge_le_iff]

variable (P Q)

/-- **The number of rows of the merge** for a nonempty shape. -/
@[simp]
theorem numRows_merge (h : (0, 0) ∈ ν) : (P.merge Q).numRows = Q 0 0 + 1 :=
  eq_of_forall_lt_iff fun r => by
    rw [lt_numRows_merge_iff, and_iff_right h, Nat.lt_succ_iff]

/-- **The number of columns of the merge** for a nonempty shape. -/
@[simp]
theorem numCols_merge (h : (0, 0) ∈ ν) : (P.merge Q).numCols = P 0 0 + 1 := by
  rw [← PlanePartition.numRows_transpose, transpose_merge, numRows_merge _ _ h]

/-- **The size of the merge** is the sum of the sizes of the two tableaux and of their shape. -/
@[simp]
theorem size_merge : (P.merge Q).size = P.size + Q.size + ν.card := by
  calc (P.merge Q).size
      = ∑ c ∈ range (ν.rowLen 0), ∑ r ∈ range (ν.colLen c), (P r c + Q r c + 1) := by
        rw [PlanePartition.size_def, merge, map_sum]
        simp [← PlanePartition.size_def]
    _ = ∑ u ∈ ν.cells, (P u.1 u.2 + Q u.1 u.2 + 1) := by
        simpa using (ν.transpose.sum_cells_eq_sum_range (N := ν.rowLen 0) (by simp)
          fun u => P u.2 u.1 + Q u.2 u.1 + 1).symm
    _ = P.size + Q.size + ν.card := by
        rw [sum_add_distrib, sum_add_distrib, ← size_eq_sum, ← size_eq_sum, ← card_eq_sum_ones]

/-! ### The bijection with plane partitions -/

variable {P Q}

/-- **The merge determines the two tableaux.** -/
@[simp]
theorem merge_inj {P' Q' : ReverseSSYT ν} : P.merge Q = P'.merge Q' ↔ P = P' ∧ Q = Q' := by
  have key {P Q P' Q' : ReverseSSYT ν} (h : P.merge Q = P'.merge Q') : P = P' :=
    ext fun i c hm => eq_of_forall_le_iff fun t => and_congr_right_iff.1
      (by rw [← lt_merge_add_right_iff (Q := Q), h, lt_merge_add_right_iff]) hm
  refine ⟨fun h => ⟨key h, key (P := Q) (Q := P) (Q' := P') ?_⟩, fun h => by rw [h.1, h.2]⟩
  rw [← transpose_merge, h, transpose_merge]

/-- **The merge is symmetric** if and only if the two tableaux are equal. -/
@[simp]
theorem isSymmetric_merge : (P.merge Q).IsSymmetric ↔ P = Q := by
  rw [PlanePartition.isSymmetric_def, transpose_merge, merge_inj, eq_comm (a := Q),
    and_self_iff]

/-- If the diagonal entries of a plane partition `π` are the row lengths of `ν`, then the numbers of
entries exceeding `c` to the right of the diagonal in row `i` of `π`, for `(i, c) ∈ ν`, form a
reverse semistandard tableau of shape `ν`. -/
private theorem exists_mem_and_le_iff (π : PlanePartition) (hν : ∀ i, ν.rowLen i = π (i, i)) :
    ∃ T : ReverseSSYT ν, ∀ i c t, (i, c) ∈ ν ∧ t ≤ T i c ↔ c < π (i, i + t) := by
  have hmem {i c t : ℕ} (h : c < π (i, i + t)) : (i, c) ∈ ν := by
    rw [YoungDiagram.mem_iff_lt_rowLen, hν]
    exact h.trans_le (π.antitone ⟨le_rfl, i.le_add_right t⟩)
  -- `μ i` has the entries of row `i` from the diagonal on as row lengths
  have hrow (i : ℕ) : ∃ μ : YoungDiagram, ∀ t, μ.rowLen t = π (i, i + t) :=
    YoungDiagram.exists_rowLen_eq (n := π.numCols)
      (fun _ _ h => π.antitone ⟨le_rfl, Nat.add_le_add_left h i⟩)
      (PlanePartition.numCols_le_iff.1 le_rfl i _ (Nat.le_add_left _ i))
  choose μ hμ using hrow
  have hcol {i c t : ℕ} : t < (μ i).colLen c ↔ c < π (i, i + t) := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hμ]
  have hf {i c t : ℕ} (hm : (i, c) ∈ ν) : t ≤ (μ i).colLen c - 1 ↔ c < π (i, i + t) := by
    have : 0 < (μ i).colLen c := hcol.2 (by simpa [YoungDiagram.mem_iff_lt_rowLen, hν] using hm)
    rw [← hcol, Nat.le_sub_one_iff_lt this]
  refine ⟨⟨fun i c => (μ i).colLen c - 1, fun {i _ _} hc _ => ?_, fun {i i' c} hi hm => ?_,
    fun {i c} hm => ?_⟩,
    fun i c t => ⟨fun h => (hf h.1).1 h.2, fun h => ⟨hmem h, (hf (hmem h)).2 h⟩⟩⟩
  · exact Nat.sub_le_sub_right ((μ i).colLen_anti _ _ hc.le) 1
  · exact (hf (ν.up_left_mem hi.le le_rfl hm)).2
      (((hf hm).1 le_rfl).trans_le (π.antitone ⟨hi.le, by dsimp only; omega⟩))
  · have : ¬ 0 < (μ i).colLen c := fun h => hm (hmem (hcol.1 h))
    omega

/-- **The merge is a bijection** from the pairs of reverse semistandard tableaux of a common shape
onto the plane partitions. -/
theorem merge_bijective : Function.Bijective
    fun x : Σ ν : YoungDiagram, ReverseSSYT ν × ReverseSSYT ν => x.2.1.merge x.2.2 := by
  refine ⟨?_, fun π => ?_⟩
  · rintro ⟨ν, P, Q⟩ ⟨ν', P', Q'⟩ h
    dsimp only at h
    obtain rfl : ν = ν' := YoungDiagram.rowLen_injective <| funext fun i => by
      rw [← merge_apply_diag P Q, h, merge_apply_diag]
    obtain ⟨rfl, rfl⟩ := merge_inj.1 h
    rfl
  · obtain ⟨ν, hν⟩ := YoungDiagram.exists_rowLen_eq (g := fun i => π (i, i)) (n := π.numRows)
      (fun i j h => π.antitone ⟨h, h⟩) (PlanePartition.numRows_le_iff.1 le_rfl _ _ le_rfl)
    obtain ⟨P, hP⟩ := exists_mem_and_le_iff π hν
    obtain ⟨Q, hQ⟩ := exists_mem_and_le_iff π.transpose (by simpa using hν)
    refine ⟨⟨ν, P, Q⟩, PlanePartition.ext fun i s => eq_of_forall_lt_iff fun c => ?_⟩
    dsimp only
    obtain h | h := le_total i s <;> obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    · rw [lt_merge_add_right_iff, hP]
    · rw [lt_merge_add_left_iff, hQ, PlanePartition.transpose_apply, Prod.swap_prod_mk]

/-- **Plane partitions are the pairs of reverse semistandard tableaux of a common shape**, through
the merge. -/
noncomputable def mergeEquiv :
    (Σ ν : YoungDiagram, ReverseSSYT ν × ReverseSSYT ν) ≃ PlanePartition :=
  .ofBijective _ merge_bijective

@[simp]
theorem mergeEquiv_apply (x : Σ ν : YoungDiagram, ReverseSSYT ν × ReverseSSYT ν) :
    mergeEquiv x = x.2.1.merge x.2.2 := (rfl)

/-- The equivalence recovers the two tableaux from their merge. -/
@[simp]
theorem mergeEquiv_symm_merge (P Q : ReverseSSYT ν) :
    mergeEquiv.symm (P.merge Q) = ⟨ν, P, Q⟩ :=
  mergeEquiv.symm_apply_apply ⟨ν, P, Q⟩

/-- The two tableaux of a plane partition merge to it. -/
@[simp]
theorem merge_mergeEquiv_symm (π : PlanePartition) :
    (mergeEquiv.symm π).2.1.merge (mergeEquiv.symm π).2.2 = π :=
  mergeEquiv.apply_symm_apply π

/-- The row lengths of the common shape of the two tableaux of a plane partition are its diagonal
entries. -/
@[simp]
theorem rowLen_fst_mergeEquiv_symm (π : PlanePartition) (i : ℕ) :
    (mergeEquiv.symm π).1.rowLen i = π (i, i) := by
  rw [← merge_apply_diag (mergeEquiv.symm π).2.1 (mergeEquiv.symm π).2.2, merge_mergeEquiv_symm]

end ReverseSSYT

namespace BoundedReverseSSYT

/-- **Plane partitions with at most `r` rows and at most `c` columns** are the pairs of reverse
semistandard tableaux of a common shape, the first with entries smaller than `c` and the second with
entries smaller than `r`, through the merge. -/
noncomputable def mergeEquiv (r c : ℕ) :
    (Σ ν : YoungDiagram, BoundedReverseSSYT c ν × BoundedReverseSSYT r ν) ≃
      {π : PlanePartition // π.numRows ≤ r ∧ π.numCols ≤ c} :=
  .ofBijective (fun x => ⟨x.2.1.val.merge x.2.2.val,
      ReverseSSYT.numRows_merge_le_iff.2 x.2.2.property,
      ReverseSSYT.numCols_merge_le_iff.2 x.2.1.property⟩) <| by
    have hval : Function.Injective (Sigma.map
        (β₁ := fun ν : YoungDiagram => BoundedReverseSSYT c ν × BoundedReverseSSYT r ν)
        (β₂ := fun ν => ReverseSSYT ν × ReverseSSYT ν) id
          fun _ => Prod.map Subtype.val Subtype.val) :=
      Function.injective_id.sigma_map fun _ => Subtype.val_injective.prodMap Subtype.val_injective
    refine ⟨fun x y h => hval (ReverseSSYT.merge_bijective.injective (Subtype.ext_iff.1 h)),
      fun ⟨π, hr, hc⟩ => ?_⟩
    · obtain ⟨⟨ν, P, Q⟩, h⟩ := ReverseSSYT.merge_bijective.surjective π
      subst h
      exact ⟨⟨ν, ⟨P, ReverseSSYT.numCols_merge_le_iff.1 hc⟩,
        ⟨Q, ReverseSSYT.numRows_merge_le_iff.1 hr⟩⟩, rfl⟩

@[simp]
theorem val_mergeEquiv_apply {r c : ℕ}
    (x : Σ ν : YoungDiagram, BoundedReverseSSYT c ν × BoundedReverseSSYT r ν) :
    (mergeEquiv r c x).val = x.2.1.val.merge x.2.2.val := (rfl)

/-- The equivalence recovers the two bounded tableaux from their merge. -/
@[simp]
theorem mergeEquiv_symm_merge {r c : ℕ} {ν : YoungDiagram} (P : BoundedReverseSSYT c ν)
    (Q : BoundedReverseSSYT r ν)
    (h : (P.val.merge Q.val).numRows ≤ r ∧ (P.val.merge Q.val).numCols ≤ c) :
    (mergeEquiv r c).symm ⟨P.val.merge Q.val, h⟩ = ⟨ν, P, Q⟩ :=
  (mergeEquiv r c).symm_apply_apply ⟨ν, P, Q⟩

/-- The two bounded tableaux of a plane partition with bounded numbers of rows and columns merge to
it. -/
@[simp]
theorem merge_mergeEquiv_symm {r c : ℕ}
    (π : {π : PlanePartition // π.numRows ≤ r ∧ π.numCols ≤ c}) :
    ((mergeEquiv r c).symm π).2.1.val.merge ((mergeEquiv r c).symm π).2.2.val = π.val := by
  rw [← val_mergeEquiv_apply, Equiv.apply_symm_apply]

/-- **Plane partitions of trace `k` with at most `r` rows and at most `c` columns** are the pairs of
reverse semistandard tableaux whose common shape is the diagram of a partition of `k`, the first
with entries smaller than `c` and the second with entries smaller than `r`, through the merge. -/
noncomputable def mergeEquivOfTrace (r c k : ℕ) :
    (Σ μ : k.Partition, BoundedReverseSSYT c (YoungDiagram.ofPartition μ) ×
      BoundedReverseSSYT r (YoungDiagram.ofPartition μ)) ≃
      {π : PlanePartition // (π.numRows ≤ r ∧ π.numCols ≤ c) ∧ π.trace = k} :=
  let β (ν : YoungDiagram) := BoundedReverseSSYT c ν × BoundedReverseSSYT r ν
  (YoungDiagram.equivPartition.symm.sigmaCongrLeft (β := fun ν => β ν.val)).trans <|
    (Equiv.subtypeSigmaEquiv β (YoungDiagram.card · = k)).symm.trans <|
      ((mergeEquiv r c).subtypeEquiv fun x => by
        rw [val_mergeEquiv_apply, ReverseSSYT.trace_merge]).trans <|
        Equiv.subtypeSubtypeEquivSubtypeInter _ (PlanePartition.trace · = k)

/-- The underlying plane partition of the equivalence at trace `k` is the merge of the two bounded
tableaux. -/
@[simp]
theorem val_mergeEquivOfTrace_apply {r c k : ℕ}
    (x : Σ μ : k.Partition, BoundedReverseSSYT c (YoungDiagram.ofPartition μ) ×
      BoundedReverseSSYT r (YoungDiagram.ofPartition μ)) :
    (mergeEquivOfTrace r c k x).val = x.2.1.val.merge x.2.2.val :=
  -- The other equivalences only repackage the shape and the bounds, so the underlying plane
  -- partition is by definition the one of `mergeEquiv`.
  val_mergeEquiv_apply ⟨YoungDiagram.ofPartition x.1, x.2⟩

/-- The equivalence recovers the partition of `k` and the two bounded tableaux from their merge. -/
@[simp]
theorem mergeEquivOfTrace_symm_merge {r c k : ℕ} {μ : k.Partition}
    (P : BoundedReverseSSYT c (YoungDiagram.ofPartition μ))
    (Q : BoundedReverseSSYT r (YoungDiagram.ofPartition μ))
    (h : ((P.val.merge Q.val).numRows ≤ r ∧ (P.val.merge Q.val).numCols ≤ c) ∧
      (P.val.merge Q.val).trace = k) :
    (mergeEquivOfTrace r c k).symm ⟨P.val.merge Q.val, h⟩ = ⟨μ, P, Q⟩ :=
  (Equiv.symm_apply_eq _).2 (Subtype.ext (val_mergeEquivOfTrace_apply ⟨μ, P, Q⟩).symm)

/-- The two bounded tableaux of a plane partition of trace `k` with bounded numbers of rows and
columns merge to it. -/
@[simp]
theorem merge_mergeEquivOfTrace_symm {r c k : ℕ}
    (π : {π : PlanePartition // (π.numRows ≤ r ∧ π.numCols ≤ c) ∧ π.trace = k}) :
    ((mergeEquivOfTrace r c k).symm π).2.1.val.merge
      ((mergeEquivOfTrace r c k).symm π).2.2.val = π.val := by
  rw [← val_mergeEquivOfTrace_apply, Equiv.apply_symm_apply]

/-- The size of the plane partition of trace `k` obtained from two bounded tableaux is `k` plus the
sizes of the tableaux. -/
theorem size_mergeEquivOfTrace {r c k : ℕ}
    (x : Σ μ : k.Partition, BoundedReverseSSYT c (YoungDiagram.ofPartition μ) ×
      BoundedReverseSSYT r (YoungDiagram.ofPartition μ)) :
    (mergeEquivOfTrace r c k x).val.size = x.2.1.val.size + x.2.2.val.size + k := by
  rw [val_mergeEquivOfTrace_apply, ReverseSSYT.size_merge, YoungDiagram.card_ofPartition]

end BoundedReverseSSYT

end TauCeti
