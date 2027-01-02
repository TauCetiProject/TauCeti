/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition.Complement
public import TauCeti.Combinatorics.Young.ReadingOrder
public import TauCeti.Combinatorics.Young.StandardTableau.Descent
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Basic

/-!
# Descents of standard skew tableaux

Let `T` be a standard tableau of skew shape `outer / inner` with `n = |outer| - |inner|` cells,
labelled by `0, …, n - 1`. A *descent* of `T` is a label `i` such that the cell labelled `i + 1`
lies in a row strictly below the row of the cell labelled `i`. The descents form a subset of
`{0, …, n - 2}`, which gives the **descent composition** of `T`, the composition of `n` cut after
the label `i` exactly when `i` is a descent, the **major index** `∑ (i + 1)` and the
**comajor index** `∑ (n - 1 - i)`, the sums running over the descents `i` of `T`.

For consecutive labels exactly one of two things happens: the cell labelled `i + 1` lies in a row
strictly below the cell labelled `i`, or in a column strictly to its right
(`TauCeti.SkewStandardYoungTableau.row_lt_iff_col_le`). So transposing a tableau complements its
descent set in `{0, …, n - 2}`, complements its descent composition, and makes the major indices of
the two tableaux add up to `n (n - 1) / 2`. For an empty inner diagram the descents, the major index
and the comajor index are those of the corresponding standard Young tableau.

For example, the shape `(2, 1) / (1)` has two standard tableaux. The one with `0` in the first row
and `1` in the second has the descent `0`, although its two cells share no column; its transpose,
with the two labels exchanged, has no descent.

## Main definitions

* `TauCeti.SkewStandardYoungTableau.descents`: the set of descents of a standard skew tableau.
* `TauCeti.SkewStandardYoungTableau.descentComposition`: its descent composition.
* `TauCeti.SkewStandardYoungTableau.majorIndex`: its major index.
* `TauCeti.SkewStandardYoungTableau.comajorIndex`: its comajor index.

## Main results

* `TauCeti.SkewStandardYoungTableau.row_lt_iff_col_le`,
  `TauCeti.SkewStandardYoungTableau.mem_descents_iff_col_le`: the dichotomy for consecutive labels,
  and the resulting description of the descents by columns.
* `TauCeti.SkewStandardYoungTableau.descentSet_bottomUpLabel_comp`: the descents are those of the
  word of bottom-up labels of the cells, listed by increasing label of the tableau.
* `TauCeti.SkewStandardYoungTableau.descents_transpose`,
  `TauCeti.SkewStandardYoungTableau.descentComposition_transpose`,
  `TauCeti.SkewStandardYoungTableau.majorIndex_add_majorIndex_transpose`: transposition complements
  the descents.
* `TauCeti.SkewStandardYoungTableau.descents_botEquiv`: for an empty inner diagram the descents are
  those of the corresponding standard Young tableau.
* `TauCeti.StandardYoungTableau.descents_transpose`, `TauCeti.standardDescentCount_transpose`: the
  case of a straight shape, and the resulting symmetry of the numbers of tableaux with given descent
  set.
* `TauCeti.StandardYoungTableau.colLen_zero_le_card_descents_add_one`: a standard Young tableau has
  at least as many descents as its shape has rows below the top one, by transposing the upper bound
  `TauCeti.StandardYoungTableau.card_descents_add_rowLen_zero_le`.
* `TauCeti.StandardYoungTableau.descents_eq_range_of_rowLen_zero_le_one`: a tableau with a single
  column of `n` cells has the descents `0, …, n - 2`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, p. 361.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Remark 6.6.52, for straight
  shapes.
-/

public section

namespace TauCeti

namespace SkewStandardYoungTableau

variable {inner outer : YoungDiagram}

/-! ### The descent set -/

/-- The zero-indexed **descents** of a standard skew tableau `T`: the labels `i` such that the
cell labelled `i + 1` lies in a row strictly below the row of the cell labelled `i`. This is the
descent set `TauCeti.descentSet` of the word of rows of the cells labelled `0, 1, …`, read in the
dual order. -/
def descents (T : SkewStandardYoungTableau inner outer) : Finset ℕ :=
  descentSet fun k => OrderDual.toDual (T.labeling.symm k).val.1

/-- A label `i` is a descent of `T` exactly when `i + 1` is a label and the cell labelled `i + 1`
lies in a row strictly below the row of the cell labelled `i`. -/
@[simp]
theorem mem_descents {T : SkewStandardYoungTableau inner outer} {i : ℕ} :
    i ∈ T.descents ↔ ∃ h : i + 1 < outer.card - inner.card,
      (T.labeling.symm ⟨i, by omega⟩).val.1 < (T.labeling.symm ⟨i + 1, h⟩).val.1 := by
  simp only [descents, mem_descentSet, OrderDual.toDual_lt_toDual]

/-- For consecutive labels `i` and `j = i + 1`, `i` is a descent of `T` exactly when the cell
labelled `j` lies in a row strictly below the row of the cell labelled `i`. -/
theorem mem_descents_iff_labeling_symm (T : SkewStandardYoungTableau inner outer)
    {i j : Fin (outer.card - inner.card)} (hij : (j : ℕ) = i + 1) :
    (i : ℕ) ∈ T.descents ↔ (T.labeling.symm i).val.1 < (T.labeling.symm j).val.1 := by
  rw [descents, mem_descentSet_iff_lt hij, OrderDual.toDual_lt_toDual]

/-- For cells `a` and `b` with consecutive labels, the label of `a` is a descent of `T` exactly when
`b` lies in a row strictly below `a`. -/
theorem mem_descents_iff_row_lt (T : SkewStandardYoungTableau inner outer)
    {a b : ↥(outer.cells \ inner.cells)} (h : (T b : ℕ) = T a + 1) :
    (T a : ℕ) ∈ T.descents ↔ a.val.1 < b.val.1 := by
  rw [T.mem_descents_iff_labeling_symm h, labeling_symm_apply_apply,
    labeling_symm_apply_apply]

/-- A label `i` is a descent of `T` exactly when some cell labelled `i + 1` lies in a row strictly
below the row of a cell labelled `i`. -/
theorem mem_descents_iff_exists_cells {T : SkewStandardYoungTableau inner outer} {i : ℕ} :
    i ∈ T.descents ↔ ∃ a b : ↥(outer.cells \ inner.cells),
      (T a : ℕ) = i ∧ (T b : ℕ) = i + 1 ∧ a.val.1 < b.val.1 := by
  constructor
  · intro h
    obtain ⟨h', hlt⟩ := mem_descents.mp h
    exact ⟨_, _, by rw [apply_labeling_symm], by rw [apply_labeling_symm], hlt⟩
  · rintro ⟨a, b, rfl, hb, hlt⟩
    exact (T.mem_descents_iff_row_lt hb).mpr hlt

/-- The descents of a standard skew tableau with `n` cells lie in `{0, …, n - 2}`. -/
theorem descents_subset_range (T : SkewStandardYoungTableau inner outer) :
    T.descents ⊆ Finset.range (outer.card - inner.card - 1) := by
  rw [descents]
  exact descentSet_subset_range _

/-- **The dichotomy for consecutive labels**: if the cell `b` carries the label after that of `a`,
then exactly one of the following holds: `b` lies in a row strictly below `a`, or `b` lies in a
column strictly to the right of `a`. -/
theorem row_lt_iff_col_le (T : SkewStandardYoungTableau inner outer)
    {a b : ↥(outer.cells \ inner.cells)} (h : (T b : ℕ) = T a + 1) :
    a.val.1 < b.val.1 ↔ b.val.2 ≤ a.val.2 := by
  constructor
  · -- Otherwise the cell in the row of `b` and the column of `a` has a label between the two.
    intro hrow
    by_contra! hcol
    let c : ↥(outer.cells \ inner.cells) := ⟨(b.val.1, a.val.2),
      YoungDiagram.mk_mem_cells_sdiff_of_le a.property b.property ⟨hrow.le, hcol.le⟩⟩
    have hac : T a < T c := T.col_strict a c rfl hrow
    have hcb : T c < T b := T.row_strict c b rfl hcol
    omega
  · -- Otherwise `b ≤ a`, so the label of `b` is at most that of `a`.
    intro hcol
    by_contra! hrow
    have hba : T b ≤ T a := T.strictMono.monotone ⟨hrow, hcol⟩
    omega

/-- For cells `a` and `b` with consecutive labels, the label of `a` is a descent of `T` exactly when
`b` lies in a column weakly to the left of `a`. -/
theorem mem_descents_iff_col_le (T : SkewStandardYoungTableau inner outer)
    {a b : ↥(outer.cells \ inner.cells)} (h : (T b : ℕ) = T a + 1) :
    (T a : ℕ) ∈ T.descents ↔ b.val.2 ≤ a.val.2 :=
  (T.mem_descents_iff_row_lt h).trans (T.row_lt_iff_col_le h)

/-- **The descents of a standard skew tableau are those of its word of labels**: listing the cells
by increasing label of `T`, the bottom-up label of the cells decreases from the cell of `i` to the
cell of `i + 1` exactly when `i` is a descent of `T`. -/
@[simp]
theorem descentSet_bottomUpLabel_comp (T : SkewStandardYoungTableau inner outer) :
    descentSet (fun k => (T.labeling.symm k : ℕ × ℕ).bottomUpLabel) = T.descents := by
  ext i
  rw [mem_descentSet, mem_descents]
  refine exists_congr fun h => ?_
  rw [Prod.bottomUpLabel_lt_bottomUpLabel_iff, or_iff_left_iff_imp]
  -- If the cell of `i + 1` lies to the left of the cell of `i`, it lies in a row strictly below.
  exact fun ⟨_, hcol⟩ => (T.row_lt_iff_col_le (by simp only [apply_labeling_symm])).mpr hcol.le

/-- **Transposition complements the descents** of a standard skew tableau with `n` cells, in the set
`{0, …, n - 2}`. -/
@[simp]
theorem descents_transpose (T : SkewStandardYoungTableau inner outer) :
    T.transpose.descents = Finset.range (outer.card - inner.card - 1) \ T.descents := by
  ext i
  simp only [mem_descents, coe_labeling_symm_transpose, Prod.fst_swap, Finset.mem_sdiff,
    Finset.mem_range, YoungDiagram.card_transpose, Fin.cast_mk, not_exists]
  have key (h : i + 1 < outer.card - inner.card) :=
    T.row_lt_iff_col_le (a := T.labeling.symm ⟨i, by omega⟩) (b := T.labeling.symm ⟨i + 1, h⟩)
      (by simp only [apply_labeling_symm])
  exact ⟨fun ⟨h, hlt⟩ => ⟨by omega, fun _ => by rwa [key h, not_le]⟩,
    fun ⟨_, hlt⟩ => ⟨by omega, by simpa only [key (by omega), not_le] using hlt (by omega)⟩⟩

/-- **The straight-shape comparison preserves the descents.** -/
@[simp]
theorem descents_botEquiv (T : SkewStandardYoungTableau ⊥ outer) :
    (botEquiv outer T).descents = T.descents := by
  ext i
  rw [StandardYoungTableau.mem_descents_iff_exists_cells, mem_descents_iff_exists_cells]
  simp

/-- **The inverse straight-shape comparison preserves the descents.** -/
@[simp]
theorem descents_botEquiv_symm (T : StandardYoungTableau outer) :
    ((botEquiv outer).symm T).descents = T.descents := by
  rw [← descents_botEquiv, Equiv.apply_symm_apply]

/-! ### The descent composition -/

/-- The **descent composition** of a standard skew tableau `T` with `n` cells: the composition of
`n` that is cut after the label `i`, counted from `0`, exactly when `i` is a descent of `T`. -/
def descentComposition (T : SkewStandardYoungTableau inner outer) :
    Composition (outer.card - inner.card) :=
  Composition.ofDescentSet _ T.descents

/-- The descent composition of `T` is the composition of its descent set. -/
theorem descentComposition_eq_ofDescentSet (T : SkewStandardYoungTableau inner outer) :
    T.descentComposition = Composition.ofDescentSet (outer.card - inner.card) T.descents := by
  rw [descentComposition]

/-- An interior point `k = i + 1` is a boundary of the descent composition of `T` exactly when `i`
is a descent of `T`. -/
theorem castSucc_mem_boundaries_descentComposition (T : SkewStandardYoungTableau inner outer)
    {i k : Fin (outer.card - inner.card)} (hik : (k : ℕ) = i + 1) :
    k.castSucc ∈ T.descentComposition.boundaries ↔ (i : ℕ) ∈ T.descents := by
  rw [descentComposition, Composition.castSucc_mem_boundaries_ofDescentSet hik]

/-- **Transposition complements the descent composition** of a standard skew tableau. -/
@[simp]
theorem descentComposition_transpose (T : SkewStandardYoungTableau inner outer) :
    T.transpose.descentComposition =
      T.descentComposition.complement.cast (by simp only [YoungDiagram.card_transpose]) := by
  rw [descentComposition, descentComposition, Composition.complement_ofDescentSet,
    Composition.cast_ofDescentSet, descents_transpose]

/-! ### The major and comajor indices -/

/-- The **major index** of a standard skew tableau `T`: the sum of `i + 1` over its descents `i`,
counted from `0`. -/
def majorIndex (T : SkewStandardYoungTableau inner outer) : ℕ :=
  maj T.descents

/-- The major index of `T` is the major index of its descent set. -/
theorem majorIndex_eq_maj (T : SkewStandardYoungTableau inner outer) :
    T.majorIndex = maj T.descents := by
  rw [majorIndex]

/-- The major index of `T` is the sum of `i + 1` over its descents `i`. -/
theorem majorIndex_eq_sum (T : SkewStandardYoungTableau inner outer) :
    T.majorIndex = ∑ i ∈ T.descents, (i + 1) := by
  rw [majorIndex, maj_def]

/-- The **comajor index** of a standard skew tableau `T` with `n` cells: the sum of `n - 1 - i`
over its descents `i`, counted from `0`. -/
def comajorIndex (T : SkewStandardYoungTableau inner outer) : ℕ :=
  comaj T.descents (outer.card - inner.card)

/-- The comajor index of `T` is the comajor index of its descent set. -/
theorem comajorIndex_eq_comaj (T : SkewStandardYoungTableau inner outer) :
    T.comajorIndex = comaj T.descents (outer.card - inner.card) := by
  rw [comajorIndex]

/-- The comajor index of `T` is the sum of `n - 1 - i` over its descents `i`, for `n` the number of
cells. -/
theorem comajorIndex_eq_sum (T : SkewStandardYoungTableau inner outer) :
    T.comajorIndex = ∑ i ∈ T.descents, (outer.card - inner.card - 1 - i) := by
  rw [comajorIndex, comaj_def]

/-- The major and comajor indices of a standard skew tableau add up to its number of cells times
its number of descents. -/
theorem majorIndex_add_comajorIndex (T : SkewStandardYoungTableau inner outer) :
    T.majorIndex + T.comajorIndex = (outer.card - inner.card) * T.descents.card :=
  maj_add_comaj fun _ hi => by
    have := (mem_descents.mp hi).1
    omega

/-- **The major indices of a standard skew tableau and of its transpose** add up to `n (n - 1) / 2`,
for `n` the number of cells. -/
theorem majorIndex_add_majorIndex_transpose (T : SkewStandardYoungTableau inner outer) :
    T.majorIndex + T.transpose.majorIndex =
      (outer.card - inner.card) * (outer.card - inner.card - 1) / 2 := by
  rw [majorIndex, majorIndex, descents_transpose, maj_add_maj_sdiff T.descents_subset_range]

/-- **The comajor indices of a standard skew tableau and of its transpose** add up to
`n (n - 1) / 2`, for `n` the number of cells. -/
theorem comajorIndex_add_comajorIndex_transpose (T : SkewStandardYoungTableau inner outer) :
    T.comajorIndex + T.transpose.comajorIndex =
      (outer.card - inner.card) * (outer.card - inner.card - 1) / 2 := by
  rw [comajorIndex, comajorIndex, descents_transpose, YoungDiagram.card_transpose,
    YoungDiagram.card_transpose, Finset.comaj_add_comaj_sdiff]

/-- The straight-shape comparison preserves the major index. -/
@[simp]
theorem majorIndex_botEquiv (T : SkewStandardYoungTableau ⊥ outer) :
    (botEquiv outer T).majorIndex = T.majorIndex := by
  rw [StandardYoungTableau.majorIndex_eq_maj, descents_botEquiv, majorIndex]

/-- The inverse straight-shape comparison preserves the major index. -/
@[simp]
theorem majorIndex_botEquiv_symm (T : StandardYoungTableau outer) :
    ((botEquiv outer).symm T).majorIndex = T.majorIndex := by
  rw [← majorIndex_botEquiv, Equiv.apply_symm_apply]

/-- The straight-shape comparison preserves the comajor index. -/
@[simp]
theorem comajorIndex_botEquiv (T : SkewStandardYoungTableau ⊥ outer) :
    (botEquiv outer T).comajorIndex = T.comajorIndex := by
  simp [StandardYoungTableau.comajorIndex_eq_comaj, comajorIndex, YoungDiagram.card]

/-- The inverse straight-shape comparison preserves the comajor index. -/
@[simp]
theorem comajorIndex_botEquiv_symm (T : StandardYoungTableau outer) :
    ((botEquiv outer).symm T).comajorIndex = T.comajorIndex := by
  rw [← comajorIndex_botEquiv, Equiv.apply_symm_apply]

end SkewStandardYoungTableau

/-! ### Transposition for straight shapes -/

/-- **Transposition complements the descents** of a standard Young tableau with `n` cells, in the
set `{0, …, n - 2}`. -/
@[simp]
theorem StandardYoungTableau.descents_transpose {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.transpose.descents = Finset.range (μ.card - 1) \ T.descents := by
  obtain ⟨T, rfl⟩ := (SkewStandardYoungTableau.botEquiv μ).surjective T
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  have h := T.descents_transpose
  rw [hbot, Nat.sub_zero] at h
  rw [SkewStandardYoungTableau.descents_botEquiv, ← h]
  ext i
  rw [StandardYoungTableau.mem_descents_iff_exists_cells,
    SkewStandardYoungTableau.mem_descents_iff_exists_cells]
  simp

/-- A standard Young tableau with `n` cells and at most one column has the descents
`0, …, n - 2`. -/
theorem StandardYoungTableau.descents_eq_range_of_rowLen_zero_le_one {μ : YoungDiagram}
    (T : StandardYoungTableau μ) (hμ : μ.rowLen 0 ≤ 1) :
    T.descents = Finset.range (μ.card - 1) := by
  have h := T.transpose.descents_eq_empty_of_colLen_zero_le_one
    (by rwa [YoungDiagram.colLen_transpose])
  rw [StandardYoungTableau.descents_transpose, Finset.sdiff_eq_empty_iff_subset] at h
  exact T.descents_subset_range.antisymm h

/-- A standard Young tableau of shape `μ` has at least one descent for each row of `μ` below the
top one. -/
theorem StandardYoungTableau.colLen_zero_le_card_descents_add_one {μ : YoungDiagram}
    (T : StandardYoungTableau μ) : μ.colLen 0 ≤ T.descents.card + 1 := by
  have h := T.transpose.card_descents_add_rowLen_zero_le
  rw [StandardYoungTableau.descents_transpose, YoungDiagram.rowLen_transpose,
    YoungDiagram.card_transpose] at h
  have hc := Finset.card_sdiff_add_card_eq_card T.descents_subset_range
  rw [Finset.card_range] at hc
  have := μ.colLen_le_card 0
  omega

/-- There are as many standard Young tableaux with `n` cells and descent set `S` as there are of the
transposed shape with the complementary descent set in `{0, …, n - 2}`. -/
theorem standardDescentCount_transpose (μ : YoungDiagram) {S : Finset ℕ}
    (hS : S ⊆ Finset.range (μ.card - 1)) :
    standardDescentCount μ.transpose S =
      standardDescentCount μ (Finset.range (μ.card - 1) \ S) := by
  rw [standardDescentCount_def, standardDescentCount_def]
  refine (Finset.card_equiv (StandardYoungTableau.transposeEquiv μ) fun T => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    StandardYoungTableau.transposeEquiv_apply, StandardYoungTableau.descents_transpose]
  exact eq_comm.trans (sdiff_eq_comm hS T.descents_subset_range)

end TauCeti
