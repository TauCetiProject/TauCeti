/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Sort
public import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Row-standard Young tableaux

A **row-standard Young tableau** of shape `μ` is a bijective filling of the cells of `μ` by
`Fin μ.card` whose entries increase strictly from left to right along each row, with no
monotonicity condition down the columns.

Because each row of `μ` has a unique strictly increasing enumeration of any prescribed set of
labels, a row-standard tableau is determined by the map `YoungTableau.rowIndex` assigning each
label to its row (`TauCeti.RowStandardTableau.rowIndex_injective`). Conversely, sorting each row
of an arbitrary `μ`-tableau `t` produces the unique row-standard tableau
`TauCeti.YoungTableau.rowStandardize t` sharing its row assignment. Row-standard tableaux
therefore serve as canonical representatives of `μ`-tabloids and index the standard basis of
Young permutation modules of symmetric groups and type-`A` Iwahori–Hecke algebras.

Relabeling followed by row-standardization equips `RowStandardTableau μ` with a transitive left
`Equiv.Perm (Fin μ.card)`-action. When two consecutive labels `a` and `a + 1` lie in distinct
rows of a row-standard tableau `t`, swapping them leaves every row strictly increasing without
re-sorting (`TauCeti.RowStandardTableau.toTableau_swap_smul_of_rowIndex_ne`).

## Main definitions

* `TauCeti.RowStandardTableau`: bijective cell fillings of shape `μ` strictly increasing along
  each row.
* `TauCeti.StandardYoungTableau.toRowStandard`: the underlying row-standard tableau of a standard
  Young tableau.
* `TauCeti.RowStandardTableau.rowSuperstandard`: the row-superstandard tableau viewed as a
  row-standard tableau.
* `TauCeti.YoungTableau.rowStandardize`: the row-standard tableau obtained by sorting each row of
  a `μ`-tableau.

## Main results

* `TauCeti.RowStandardTableau.rowIndex_injective`: a row-standard tableau is uniquely determined
  by the row of each label.
* `TauCeti.RowStandardTableau.sigma_rowCount_injective`: the row counts
  (`TauCeti.YoungTableau.rowCount`) determine a row-standard tableau together with its shape, so
  dominance is antisymmetric on row-standard tableaux even across shapes. For standard tableaux
  the row counts of the transpose do too
  (`TauCeti.StandardYoungTableau.sigma_rowCount_transpose_injective`).
* `TauCeti.YoungTableau.rowIndex_rowStandardize`: row-standardization preserves the row of every
  label.
* `TauCeti.RowStandardTableau.toTableau_swap_smul_of_rowIndex_ne`: swapping consecutive labels in
  distinct rows preserves row-standardness on the nose.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Section 3.1.
-/

public section

namespace TauCeti

/-- A row-standard Young tableau of shape `μ` is a bijective labeling of the cells of `μ` by
`Fin μ.card` whose entries increase strictly from left to right along each row. -/
structure RowStandardTableau (μ : YoungDiagram) where
  /-- The underlying Young tableau. -/
  toTableau : YoungTableau μ
  /-- Labels increase strictly from left to right along each row. -/
  row_strict' : ∀ {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
    toTableau ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ < toTableau ⟨(i, j₂), hcell⟩

namespace RowStandardTableau

variable {μ : YoungDiagram}

/-- A row-standard tableau coerces to its cell-labeling function `↥μ.cells → Fin μ.card`. -/
instance instFunLike : FunLike (RowStandardTableau μ) ↥μ.cells (Fin μ.card) where
  coe t := t.toTableau
  coe_injective t u h := by
    cases t
    cases u
    congr
    exact Equiv.ext (congrFun h)

/-- The underlying function of a row-standard tableau is its underlying tableau. -/
@[simp]
theorem coe_toTableau (t : RowStandardTableau μ) : ⇑t.toTableau = t :=
  (rfl)

/-- Evaluating the underlying tableau agrees with evaluating the row-standard tableau. -/
@[simp]
theorem toTableau_apply (t : RowStandardTableau μ) (c : ↥μ.cells) : t.toTableau c = t c :=
  (rfl)

/-- Two row-standard tableaux are equal when all of their entries agree. -/
@[ext]
theorem ext {t u : RowStandardTableau μ} (h : ∀ c, t c = u c) : t = u :=
  DFunLike.ext t u h

/-- The entries of a row-standard tableau form a bijection. -/
theorem bijective (t : RowStandardTableau μ) : Function.Bijective t :=
  t.toTableau.bijective

/-- The entries of a row-standard tableau are injective. -/
theorem injective (t : RowStandardTableau μ) : Function.Injective t :=
  t.toTableau.injective

/-- Every label occurs in a row-standard tableau. -/
theorem surjective (t : RowStandardTableau μ) : Function.Surjective t :=
  t.toTableau.surjective

/-- Entries of a row-standard tableau increase strictly from left to right along each row. -/
theorem row_strict (t : RowStandardTableau μ) {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ) :
    t ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ < t ⟨(i, j₂), hcell⟩ :=
  t.row_strict' h hcell

/-- Of two labels in the same row of a row-standard tableau, the one in the earlier column
is the smaller (allowing equality). -/
theorem le_of_colIndex_le (t : RowStandardTableau μ) {a b : Fin μ.card}
    (hrow : YoungTableau.rowIndex t.toTableau a = YoungTableau.rowIndex t.toTableau b)
    (hcol : YoungTableau.colIndex t.toTableau a ≤ YoungTableau.colIndex t.toTableau b) : a ≤ b := by
  obtain ⟨⟨⟨i, j⟩, hc⟩, rfl⟩ := t.toTableau.surjective a
  obtain ⟨⟨⟨i', j'⟩, hd⟩, rfl⟩ := t.toTableau.surjective b
  simp only [YoungTableau.rowIndex_apply, YoungTableau.colIndex_apply] at hrow hcol
  subst i'
  rcases hcol.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (t.row_strict h hd).le

/-- Row-standard tableaux of a fixed shape form a finite type. -/
noncomputable instance instFintype (μ : YoungDiagram) : Fintype (RowStandardTableau μ) :=
  FunLike.fintype (RowStandardTableau μ)

/-! ### Uniqueness from the row assignment -/

/-- **A row-standard tableau is uniquely determined by the row of each label.** -/
theorem rowIndex_injective :
    Function.Injective (fun t : RowStandardTableau μ => YoungTableau.rowIndex t.toTableau) := by
  intro t u h
  dsimp only at h
  refine ext fun ⟨⟨i, j⟩, hc⟩ => ?_
  set s : Finset (Fin μ.card) :=
    Finset.univ.filter fun y => YoungTableau.rowIndex t.toTableau y = i
  have hs : s.card = μ.rowLen i := YoungTableau.card_filter_rowIndex_eq t.toTableau i
  have hrow : ∀ (v : RowStandardTableau μ),
      YoungTableau.rowIndex v.toTableau = YoungTableau.rowIndex t.toTableau →
      (fun k : Fin (μ.rowLen i) => v ⟨(i, k.val), YoungDiagram.mem_iff_lt_rowLen.mpr k.isLt⟩) =
        s.orderEmbOfFin hs := fun v hv =>
    Finset.orderEmbOfFin_unique hs
      (fun k => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [← hv]; exact YoungTableau.rowIndex_apply v.toTableau _⟩)
      (fun _ _ hlt => v.row_strict (Fin.lt_def.mp hlt) _)
  exact congrFun ((hrow t rfl).trans (hrow u h.symm).symm)
    ⟨j, YoungDiagram.mem_iff_lt_rowLen.mp hc⟩

/-- Two row-standard tableaux have the same row assignment exactly when they are equal. -/
@[simp]
theorem rowIndex_eq_iff {t u : RowStandardTableau μ} :
    YoungTableau.rowIndex t.toTableau = YoungTableau.rowIndex u.toTableau ↔ t = u :=
  rowIndex_injective.eq_iff

/-- If the column indices of a tableau are monotone in the labels, and each row of a
row-standard tableau meets each of its columns at most once, the two column assignments agree.
This identifies the columns of a collision-free row-standard matching of equal shapes. -/
theorem colIndex_eq_of_monotone_of_injective (s : RowStandardTableau μ) (t : YoungTableau μ)
    (ht : Monotone (YoungTableau.colIndex t))
    (hinj : Function.Injective fun k =>
      (YoungTableau.rowIndex s.toTableau k, YoungTableau.colIndex t k)) :
    YoungTableau.colIndex t = YoungTableau.colIndex s.toTableau := by
  open YoungTableau in
  have hbound (k : Fin μ.card) : colIndex t k < μ.rowLen (rowIndex s.toTableau k) := by
    let u := relabelPerm t s.toTableau
    have hu (x : Fin μ.card) : colIndex s.toTableau (u x) = colIndex t x := by
      simp only [u, relabelPerm_apply, colIndex_def, Equiv.symm_apply_apply]
    simpa only [hu] using colIndex_lt_rowLen_of_injective s.toTableau u
      (fun a b h => hinj (by simpa only [hu] using h)) k
  open YoungTableau in
  have hrow (i : ℕ) : ∀ j : Fin (μ.rowLen i),
      colIndex t (s ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩) = j := by
    let f (j : Fin (μ.rowLen i)) : Fin (μ.rowLen i) :=
      ⟨colIndex t (s ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩), by
        simpa only [← toTableau_apply, rowIndex_apply] using
          hbound (s ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩)⟩
    have hf : StrictMono f := by
      intro a b hab
      have hle := ht (s.row_strict (Fin.lt_def.mp hab)
        (YoungDiagram.mem_iff_lt_rowLen.mpr b.isLt)).le
      apply Fin.mk_lt_mk.mpr
      refine lt_of_le_of_ne hle ?_
      intro he
      have heq := hinj (Prod.ext (by simp only [← toTableau_apply, rowIndex_apply]) he)
      have heq' := congrArg (fun k => colIndex s.toTableau k) heq
      simp only [← toTableau_apply, colIndex_apply] at heq'
      exact (ne_of_lt hab) (Fin.ext heq')
    intro j
    exact congrArg Fin.val (congrFun hf.eq_id j)
  funext k
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := s.surjective k
  simpa only [← toTableau_apply, YoungTableau.colIndex_apply] using
    hrow i ⟨j, YoungDiagram.mem_iff_lt_rowLen.mp hij⟩

end RowStandardTableau

namespace StandardYoungTableau

variable {μ : YoungDiagram}

/-- Forget column monotonicity to view a standard Young tableau as a row-standard tableau. -/
def toRowStandard (T : StandardYoungTableau μ) : RowStandardTableau μ where
  toTableau := T.toTableau
  row_strict' := T.row_strict'

/-- The underlying tableau of `T.toRowStandard` is `T.toTableau`. -/
@[simp]
theorem toRowStandard_toTableau (T : StandardYoungTableau μ) :
    T.toRowStandard.toTableau = T.toTableau :=
  (rfl)

/-- Evaluating `T.toRowStandard` agrees with evaluating `T`. -/
@[simp]
theorem toRowStandard_apply (T : StandardYoungTableau μ) (c : ↥μ.cells) :
    T.toRowStandard c = T c :=
  (rfl)

/-- Viewing standard Young tableaux as row-standard tableaux is injective. -/
theorem toRowStandard_injective : Function.Injective (toRowStandard (μ := μ)) :=
  fun _ _ h => ext fun c => congrArg (· c) h

end StandardYoungTableau

open YoungTableau in
/-- **The row counts determine a row-standard tableau and its shape.** Counting all the labels in
the first rows gives the row lengths of the shape, and then the counts give the row of each
label. -/
theorem RowStandardTableau.sigma_rowCount_injective :
    Function.Injective fun T : Σ μ : YoungDiagram, RowStandardTableau μ =>
      rowCount T.2.toTableau := by
  rintro ⟨μ, T⟩ ⟨ν, U⟩ h
  replace h (m i : ℕ) : rowCount T.toTableau m i = rowCount U.toTableau m i :=
    congrFun₂ h m i
  -- Once the cutoff exceeds every label, the row counts are the partial sums of the row lengths.
  have hsum {κ : YoungDiagram} (V : YoungTableau κ) {m : ℕ} (hm : κ.card ≤ m) (i : ℕ) :
      rowCount V m i = (κ.rowLens.take (i + 1)).sum := by
    simp only [rowCount_def, ← card_filter_rowIndex_lt V, Nat.lt_succ_iff,
      fun k : Fin κ.card => k.isLt.trans_le hm, true_and]
  have htake (i : ℕ) : (μ.rowLens.take i).sum = (ν.rowLens.take i).sum := by
    cases i with
    | zero => simp
    | succ i => rw [← hsum T.toTableau (le_max_left _ ν.card),
        ← hsum U.toTableau (le_max_right μ.card _), h]
  obtain rfl : μ = ν := YoungDiagram.rowLen_injective <| funext fun i => by
    have := htake (i + 1)
    rwa [YoungDiagram.sum_take_succ_rowLens, YoungDiagram.sum_take_succ_rowLens, htake i,
      Nat.add_left_cancel_iff] at this
  obtain rfl : T = U :=
    rowIndex_injective (rowIndex_eq_of_rowCount_eq fun m _ i _ => h m i)
  rfl

namespace StandardYoungTableau

open YoungTableau

/-- **The row counts determine a standard tableau and its shape.** -/
theorem sigma_rowCount_injective :
    Function.Injective fun T : Σ μ : YoungDiagram, StandardYoungTableau μ =>
      rowCount T.2.toTableau := by
  simpa only [Function.comp_def, Sigma.map, id_eq, toRowStandard_toTableau] using
    RowStandardTableau.sigma_rowCount_injective.comp
      (Function.injective_id.sigma_map fun _ => toRowStandard_injective)

/-- **The row counts of the transpose determine a standard tableau and its shape.** -/
theorem sigma_rowCount_transpose_injective :
    Function.Injective fun T : Σ μ : YoungDiagram, StandardYoungTableau μ =>
      rowCount T.2.transpose.toTableau := by
  simpa only [Function.comp_def, Sigma.map, transposeEquiv_apply] using
    sigma_rowCount_injective.comp
      ((Function.Involutive.injective YoungDiagram.transpose_transpose).sigma_map
        fun μ => (transposeEquiv μ).injective)

end StandardYoungTableau

namespace RowStandardTableau

variable {μ : YoungDiagram}

/-- A row-standard tableau is standard exactly when its adjacent column entries increase. -/
theorem exists_standard_toRowStandard_iff (t : RowStandardTableau μ) :
    (∃ T : StandardYoungTableau μ, T.toRowStandard = t) ↔
      ∀ (i j : ℕ) (hc : (i + 1, j) ∈ μ),
        t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩ < t ⟨(i + 1, j), hc⟩ := by
  constructor
  · rintro ⟨T, rfl⟩ i j hc
    simpa only [StandardYoungTableau.toRowStandard_apply] using
      T.col_strict (Nat.lt_succ_self i) hc
  · intro hadj
    refine ⟨⟨t.toTableau, t.row_strict', ?_⟩, ?_⟩
    · intro i₁ i₂ j h hc
      -- All the cells through row `i₂` exist, so adjacent comparisons give a strictly
      -- increasing function on `Fin (i₂ + 1)`.
      let f : Fin (i₂ + 1) → Fin μ.card := fun r =>
        t ⟨(r, j), μ.up_left_mem (by omega) le_rfl hc⟩
      have hf : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun r =>
        hadj r j (μ.up_left_mem (by omega) le_rfl hc)
      exact hf (a := ⟨i₁, by omega⟩) (b := ⟨i₂, by omega⟩) h
    · apply rowIndex_injective
      dsimp only
      rw [StandardYoungTableau.toRowStandard_toTableau]

/-- Every nonstandard row-standard tableau has an inversion in two adjacent rows of a column. -/
theorem exists_adjacent_col_inversion (t : RowStandardTableau μ)
    (h : ¬ ∃ T : StandardYoungTableau μ, T.toRowStandard = t) :
    ∃ (i j : ℕ) (hc : (i + 1, j) ∈ μ),
      t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩ := by
  rw [exists_standard_toRowStandard_iff] at h
  push Not at h
  obtain ⟨i, j, hc, hle⟩ := h
  refine ⟨i, j, hc, lt_of_le_of_ne hle ?_⟩
  intro he
  have hc' := congrArg (fun c : ↥μ.cells => c.val.1) (t.injective he)
  simp only at hc'
  omega

/-- The row-superstandard tableau of shape `μ`, viewed as a row-standard tableau. -/
noncomputable def rowSuperstandard (μ : YoungDiagram) : RowStandardTableau μ :=
  (StandardYoungTableau.rowSuperstandard μ).toRowStandard

/-- The underlying tableau of `RowStandardTableau.rowSuperstandard` is that of
`StandardYoungTableau.rowSuperstandard`. -/
@[simp]
theorem rowSuperstandard_toTableau (μ : YoungDiagram) :
    (rowSuperstandard μ).toTableau = (StandardYoungTableau.rowSuperstandard μ).toTableau :=
  (rfl)

/-- The row-superstandard tableau labels each cell by its reading index. -/
@[simp]
theorem rowSuperstandard_apply_val (μ : YoungDiagram) (c : ↥μ.cells) :
    (rowSuperstandard μ c).val = YoungDiagram.readingIndex μ c.val :=
  StandardYoungTableau.rowSuperstandard_apply_val μ c

/-- Every Young diagram carries a row-standard tableau. -/
instance instNonempty (μ : YoungDiagram) : Nonempty (RowStandardTableau μ) :=
  ⟨rowSuperstandard μ⟩

end RowStandardTableau

namespace StandardYoungTableau

/-- The standard row-superstandard tableau, viewed as a row-standard tableau, is
`RowStandardTableau.rowSuperstandard`. -/
@[simp]
theorem toRowStandard_rowSuperstandard (μ : YoungDiagram) :
    (rowSuperstandard μ).toRowStandard = RowStandardTableau.rowSuperstandard μ :=
  (rfl)

end StandardYoungTableau

namespace YoungTableau

variable {μ : YoungDiagram}

/-- The entry in cell `c` obtained after sorting each row of `t` in increasing order. -/
private def rowStandardizeFun (t : YoungTableau μ) (c : ↥μ.cells) : Fin μ.card :=
  (Finset.univ.filter fun y => rowIndex t y = c.val.1).orderEmbOfFin
    (card_filter_rowIndex_eq t c.val.1) ⟨c.val.2, YoungDiagram.mem_iff_lt_rowLen.mp c.property⟩

private theorem rowStandardizeFun_surjective (t : YoungTableau μ) :
    Function.Surjective (rowStandardizeFun t) := by
  intro x
  set i := rowIndex t x
  have hx : x ∈ (Finset.univ.filter fun y => rowIndex t y = i : Set (Fin μ.card)) := by
    simp [i]
  rw [← Finset.range_orderEmbOfFin _ (card_filter_rowIndex_eq t i)] at hx
  obtain ⟨j, hj⟩ := hx
  exact ⟨⟨(i, j.val), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩, hj⟩

/-- **Row-standardization** of a `μ`-tableau `t`: the unique row-standard tableau obtained by
sorting the labels of each row of `t` into strictly increasing order. -/
noncomputable def rowStandardize (t : YoungTableau μ) : RowStandardTableau μ where
  toTableau := Equiv.ofBijective (rowStandardizeFun t)
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨rowStandardizeFun_surjective t, by simp⟩)
  row_strict' {i j₁ j₂} h hcell := by
    simp only [Equiv.ofBijective_apply]
    exact ((Finset.univ.filter fun y => rowIndex t y = i).orderEmbOfFin
      (card_filter_rowIndex_eq t i)).strictMono (Fin.lt_def.mpr h)

/-- Row-standardization preserves the row of every label. -/
@[simp]
theorem rowIndex_rowStandardize (t : YoungTableau μ) :
    rowIndex (rowStandardize t).toTableau = rowIndex t := by
  funext x
  obtain ⟨c, rfl⟩ := (rowStandardize t).toTableau.surjective x
  rw [rowIndex_apply]
  have hmem : (rowStandardize t).toTableau c ∈
      Finset.univ.filter fun y => rowIndex t y = c.val.1 := by
    rw [rowStandardize, Equiv.ofBijective_apply]
    exact Finset.orderEmbOfFin_mem _ _ _
  exact (Finset.mem_filter.mp hmem).2.symm

/-- Row-standardizing an already row-standard tableau returns it unchanged. -/
@[simp]
theorem rowStandardize_toTableau (t : RowStandardTableau μ) :
    rowStandardize t.toTableau = t :=
  RowStandardTableau.rowIndex_injective (rowIndex_rowStandardize t.toTableau)

/-- Two tableaux have the same row-standardization exactly when they put every label in the
same row. -/
theorem rowStandardize_eq_iff {t u : YoungTableau μ} :
    rowStandardize t = rowStandardize u ↔ rowIndex t = rowIndex u := by
  rw [← RowStandardTableau.rowIndex_eq_iff, rowIndex_rowStandardize, rowIndex_rowStandardize]

end YoungTableau

namespace RowStandardTableau

variable {μ : YoungDiagram}

/-- Permutations of `Fin μ.card` act on row-standard `μ`-tableaux by relabeling and sorting each
row into strictly increasing order. -/
noncomputable instance instSMul :
    SMul (Equiv.Perm (Fin μ.card)) (RowStandardTableau μ) where
  smul σ t := YoungTableau.rowStandardize (YoungTableau.relabel σ t.toTableau)

/-- Acting by `σ` relabels the underlying tableau and row-standardizes the result. -/
theorem smul_def (σ : Equiv.Perm (Fin μ.card)) (t : RowStandardTableau μ) :
    σ • t = YoungTableau.rowStandardize (YoungTableau.relabel σ t.toTableau) :=
  (rfl)

/-- Acting by `σ` moves each label `k` to the row occupied by `σ⁻¹ k` in `t`. -/
@[simp]
theorem rowIndex_smul (σ : Equiv.Perm (Fin μ.card)) (t : RowStandardTableau μ)
    (k : Fin μ.card) :
    YoungTableau.rowIndex (σ • t).toTableau k = YoungTableau.rowIndex t.toTableau (σ⁻¹ k) := by
  rw [smul_def, YoungTableau.rowIndex_rowStandardize, YoungTableau.rowIndex_relabel]

/-- Relabeling followed by row-standardization is a left `Equiv.Perm (Fin μ.card)`-action on
row-standard `μ`-tableaux. -/
noncomputable instance instMulAction :
    MulAction (Equiv.Perm (Fin μ.card)) (RowStandardTableau μ) where
  one_smul t := rowIndex_injective <| by
    dsimp only
    ext k
    rw [rowIndex_smul, inv_one, Equiv.Perm.one_apply]
  mul_smul σ τ t := rowIndex_injective <| by
    dsimp only
    ext k
    simp only [rowIndex_smul, mul_inv_rev, Equiv.Perm.mul_apply]

/-- Row-standardization is equivariant with respect to relabeling. -/
@[simp]
theorem _root_.TauCeti.YoungTableau.rowStandardize_relabel
    (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    YoungTableau.rowStandardize (YoungTableau.relabel σ t) = σ • YoungTableau.rowStandardize t :=
  rowIndex_injective <| by
    dsimp only
    ext k
    simp

/-- The symmetric group acts transitively on the row-standard tableaux of a fixed shape. -/
theorem exists_smul_eq (t u : RowStandardTableau μ) :
    ∃ σ : Equiv.Perm (Fin μ.card), σ • t = u := by
  obtain ⟨σ, hσ⟩ := YoungTableau.exists_relabel_eq t.toTableau u.toTableau
  exact ⟨σ, by rw [smul_def, hσ, YoungTableau.rowStandardize_toTableau]⟩

/-- Swapping two labels that lie in the same row fixes the row-standard tableau. -/
theorem swap_smul_eq_self_of_rowIndex_eq {t : RowStandardTableau μ} {a b : Fin μ.card}
    (hrow : YoungTableau.rowIndex t.toTableau a = YoungTableau.rowIndex t.toTableau b) :
    Equiv.swap a b • t = t :=
  rowIndex_injective <| by
    dsimp only
    ext k
    rw [rowIndex_smul, Equiv.Perm.inv_def, Equiv.symm_swap]
    rcases eq_or_ne k a with rfl | hka
    · rw [Equiv.swap_apply_left, hrow]
    · rcases eq_or_ne k b with rfl | hkb
      · rw [Equiv.swap_apply_right, hrow]
      · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]

/-- **Swapping consecutive labels in distinct rows preserves row-standardness without
re-sorting.** Since no label lies strictly between `a` and `a + 1` and they occupy distinct
rows, relabeling `t` by `Equiv.swap a b` already leaves every row strictly increasing. -/
theorem toTableau_swap_smul_of_rowIndex_ne {t : RowStandardTableau μ} {a b : Fin μ.card}
    (hab : (a : ℕ) + 1 = (b : ℕ))
    (hrow : YoungTableau.rowIndex t.toTableau a ≠ YoungTableau.rowIndex t.toTableau b) :
    (Equiv.swap a b • t).toTableau = YoungTableau.relabel (Equiv.swap a b) t.toTableau := by
  let u : RowStandardTableau μ :=
    { toTableau := YoungTableau.relabel (Equiv.swap a b) t.toTableau
      row_strict' := fun {i j₁ j₂} hlt hcell => by
        simp only [YoungTableau.relabel_apply, toTableau_apply]
        set x := t ⟨(i, j₁), μ.up_left_mem le_rfl hlt.le hcell⟩ with hx_def
        set y := t ⟨(i, j₂), hcell⟩ with hy_def
        have hxy : (x : ℕ) < (y : ℕ) := Fin.lt_def.mp (t.row_strict hlt hcell)
        have hnot : ¬ (x = a ∧ y = b) := by
          rintro ⟨rfl, rfl⟩
          apply hrow
          rw [hx_def, hy_def, ← toTableau_apply, ← toTableau_apply,
            YoungTableau.rowIndex_apply, YoungTableau.rowIndex_apply]
        have hxne : x ≠ a → (x : ℕ) ≠ (a : ℕ) := Fin.val_ne_of_ne
        have hxbne : x ≠ b → (x : ℕ) ≠ (b : ℕ) := Fin.val_ne_of_ne
        have hyne : y ≠ a → (y : ℕ) ≠ (a : ℕ) := Fin.val_ne_of_ne
        have hybne : y ≠ b → (y : ℕ) ≠ (b : ℕ) := Fin.val_ne_of_ne
        rw [Fin.lt_def, Equiv.swap_apply_def, Equiv.swap_apply_def]
        split_ifs <;> omega }
  have hu : Equiv.swap a b • t = u := by
    rw [smul_def]
    exact YoungTableau.rowStandardize_toTableau u
  exact congrArg toTableau hu

end RowStandardTableau

end TauCeti
