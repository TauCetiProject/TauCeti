/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor
import Mathlib.Data.Rat.Init

/-!
# Leading-row fillings of a Young diagram and the Levi-summand lift

Removing the first `q` rows from a Young diagram `μ` produces the diagram `dropRows μ q` whose
column heights are `μ.colLen j - q`. Given a column-strict filling `T₀` of `dropRows μ q` in `M`
letters, prepending the `q` leading letters `0, …, q - 1` to each column (truncated to the column
height when `μ.colLen j ≤ q`) and shifting the entries of `T₀` by `q` yields a column-strict
filling `leadingWedge q T₀` of `μ` in `q + M` letters.

The linear map `leadingWedgeMatrix R q M μ` sends each basis tensor `T₀` to `leadingWedge q T₀`.
Evaluated on block-diagonal arrays `blockDiagOne q y = diag(1_q, y)`, the bideterminants of
column-strict fillings vanish outside the image of `leadingWedge q` and restrict to the
bideterminants of `dropRows μ q` on the image. Consequently, `leadingWedgeMatrix` intertwines the
evaluation vectors of `y` and `blockDiagOne q y`, and maps the image of the tensor embedding of
`dropRows μ q` into that of `μ` over every commutative ring `R`.

## Main definitions

* `TauCeti.DualWeylModule.dropRows μ q`: the Young diagram obtained by deleting the first `q` rows
  of `μ`.
* `TauCeti.DualWeylModule.leadingWedge q T₀`: the column-strict filling of `μ` in `q + M` letters
  obtained by prepending the `q` leading letters to `T₀`.
* `TauCeti.DualWeylModule.blockDiagOne q y`: the `(q + M) × (q + n)` block-diagonal matrix
  `diag(1_q, y)`.
* `TauCeti.DualWeylModule.leadingWedgeMatrix R q M μ`: the indicator matrix sending each basis
  tensor `T₀` of `dropRows μ q` to `leadingWedge q T₀`.

## Main results

* `TauCeti.DualWeylModule.leadingWedge_injective`: `leadingWedge q` is injective.
* `TauCeti.DualWeylModule.eval_bideterminant_blockDiagOne_leadingWedge` and
  `TauCeti.DualWeylModule.eval_bideterminant_blockDiagOne_eq_zero`: evaluation of column-strict
  bideterminants at `blockDiagOne q y`.
* `TauCeti.DualWeylModule.leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector`:
  `Λ♭ *ᵥ (ι_{μ♭} *ᵥ ev_y) = ι_μ *ᵥ ev_{diag(1, y)}` over every commutative ring `R`.
* `TauCeti.DualWeylModule.exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrix`: for every
  commutative ring `R` and every `ζ`, there exists `η` with
  `ι_μ *ᵥ η = Λ♭ *ᵥ (ι_{μ♭} *ᵥ ζ)`.

## Provenance

Adapted and generalized from `New.flatColumns`, `New.leadingWedge`, `New.blockArray`,
`New.leadingWedgeMatrix`, `New.aeval_fillingPoly_leadingWedge`,
`New.leadingWedgeMatrix_mulVec_weylEval`, and
`New.exists_fillingMatrix_mulVec_eq_leadingWedgeMatrix_mulVec` in
`src/Lib/GLn/SchurModule/LeadingRows.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision `72fead1`,
where these results were stated over `ℤ` for multi-colour Borel semi-invariants; here they are
proved over every commutative ring `R` in the standard bideterminant basis.
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti.DualWeylModule

section DropRows

/-- The Young diagram obtained by removing the first `q` rows of `μ`. -/
def dropRows (μ : YoungDiagram) (q : ℕ) : YoungDiagram where
  cells := (μ.cells.filter fun c ↦ q ≤ c.fst).image fun c ↦ (c.fst - q, c.snd)
  isLowerSet := by
    intro a b hab ha
    rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
    have hc' := Finset.mem_filter.mp hc
    have h1 : b.fst ≤ c.fst - q := hab.left
    have := hc'.right
    have hmem : (q + b.fst, b.snd) ∈ μ :=
      μ.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, hab.right⟩)
        ((YoungDiagram.mem_cells _).mp hc'.left)
    exact Finset.mem_image.mpr ⟨(q + b.fst, b.snd),
      Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hmem, Nat.le_add_right q b.fst⟩,
      by simp⟩

@[simp]
theorem mem_dropRows {μ : YoungDiagram} {q i j : ℕ} :
    (i, j) ∈ dropRows μ q ↔ (q + i, j) ∈ μ := by
  rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells]
  simp only [dropRows, Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨c, ⟨hc, hq⟩, hce⟩ ↦ ?_, fun h ↦ ⟨(q + i, j), ⟨h, Nat.le_add_right q i⟩, by simp⟩⟩
  have h1 : c.fst - q = i := congrArg Prod.fst hce
  have h2 : c.snd = j := congrArg Prod.snd hce
  have hc_eq : (q + i, j) = c := Prod.ext (by omega) h2.symm
  rwa [hc_eq]

@[simp]
theorem rowLen_dropRows (μ : YoungDiagram) (q i : ℕ) :
    (dropRows μ q).rowLen i = μ.rowLen (q + i) := by
  refine le_antisymm ?_ ?_ <;> by_contra h
  · have hlt : μ.rowLen (q + i) < (dropRows μ q).rowLen i := not_le.mp h
    have hm := mem_dropRows.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)
  · have hlt : (dropRows μ q).rowLen i < μ.rowLen (q + i) := not_le.mp h
    have hm := mem_dropRows.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)

@[simp]
theorem colLen_dropRows (μ : YoungDiagram) (q j : ℕ) :
    (dropRows μ q).colLen j = μ.colLen j - q := by
  refine le_antisymm ?_ ?_ <;> by_contra h
  · have hlt : μ.colLen j - q < (dropRows μ q).colLen j := not_le.mp h
    have hm := mem_dropRows.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
    have := YoungDiagram.mem_iff_lt_colLen.mp hm
    omega
  · have : (dropRows μ q).colLen j < μ.colLen j - q := not_le.mp h
    have hm : ((dropRows μ q).colLen j, j) ∈ dropRows μ q :=
      mem_dropRows.mpr (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hm)

end DropRows

section LeadingWedge

variable {q M n : ℕ} {μ : YoungDiagram}

/-- Prepending the `q` leading letters `0, …, q - 1` to each column of a column-strict filling
`T₀` of `dropRows μ q` in `M` letters, and shifting the letters of `T₀` by `q`, gives a
column-strict filling of `μ` in `q + M` letters. -/
def leadingWedge (q : ℕ) (T₀ : ColumnStrictFilling M (dropRows μ q)) :
    ColumnStrictFilling (q + M) μ :=
  ColumnStrictFilling.ofFilling
    (fun i j hij ↦
      if hi : i < q then Fin.castAdd M ⟨i, hi⟩
      else Fin.natAdd q
        (T₀.filling (i - q) j (mem_dropRows.mpr (by rwa [Nat.add_sub_of_le (by omega)]))))
    (fun {i₁ i₂ j} h₁ h₂ hlt ↦ by
      by_cases hi₁ : i₁ < q <;> by_cases hi₂ : i₂ < q
      · simp [hi₁, hi₂, Fin.lt_def, hlt]
      · simp only [hi₁, ↓reduceDIte, hi₂, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega
      · omega
      · simp only [hi₁, ↓reduceDIte, hi₂, Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left]
        exact T₀.filling_col_strict _ _ (by omega))

theorem filling_leadingWedge (T₀ : ColumnStrictFilling M (dropRows μ q)) {i j : ℕ}
    (hij : (i, j) ∈ μ) :
    (leadingWedge q T₀).filling i j hij =
      if hi : i < q then Fin.castAdd M ⟨i, hi⟩
      else Fin.natAdd q
        (T₀.filling (i - q) j (mem_dropRows.mpr (by rwa [Nat.add_sub_of_le (by omega)]))) := by
  rw [leadingWedge, ColumnStrictFilling.filling_ofFilling]
  intro i₁ i₂ j h₁ h₂ hlt
  by_cases hi₁ : i₁ < q <;> by_cases hi₂ : i₂ < q
  · simp [hi₁, hi₂, Fin.lt_def, hlt]
  · simp only [hi₁, ↓reduceDIte, hi₂, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · omega
  · simp only [hi₁, ↓reduceDIte, hi₂, Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left]
    exact T₀.filling_col_strict _ _ (by omega)

@[simp]
theorem filling_leadingWedge_of_lt (T₀ : ColumnStrictFilling M (dropRows μ q)) {i j : ℕ}
    (hij : (i, j) ∈ μ) (hi : i < q) :
    (leadingWedge q T₀).filling i j hij = Fin.castAdd M ⟨i, hi⟩ := by
  rw [filling_leadingWedge]
  simp [hi]

@[simp]
theorem filling_leadingWedge_add (T₀ : ColumnStrictFilling M (dropRows μ q)) {i j : ℕ}
    (hij : (i, j) ∈ dropRows μ q) :
    (leadingWedge q T₀).filling (q + i) j (mem_dropRows.mp hij) =
      Fin.natAdd q (T₀.filling i j hij) := by
  have hnot : ¬ q + i < q := by omega
  rw [filling_leadingWedge]
  simp [hnot]

/-- `leadingWedge q` is injective on column-strict fillings. -/
theorem leadingWedge_injective :
    Function.Injective (leadingWedge (M := M) (μ := μ) q) := by
  intro T₁ T₂ h
  refine ColumnStrictFilling.ext fun i j hij ↦ ?_
  have hcell := congrArg (fun S : ColumnStrictFilling (q + M) μ ↦
    S.filling (q + i) j (mem_dropRows.mp hij)) h
  rw [filling_leadingWedge_add T₁ hij, filling_leadingWedge_add T₂ hij] at hcell
  exact Fin.natAdd_injective _ _ hcell

/-- A column-strict filling `S` of `μ` in `q + M` letters lies in the range of `leadingWedge q`
if and only if every cell in the first `q` rows holds its own row index. -/
theorem mem_range_leadingWedge_iff {S : ColumnStrictFilling (q + M) μ} :
    S ∈ Set.range (leadingWedge (M := M) (μ := μ) q) ↔
      ∀ (i j : ℕ) (hij : (i, j) ∈ μ), i < q → (S.filling i j hij).val = i := by
  refine ⟨?_, fun hall ↦ ?_⟩
  · rintro ⟨T₀, rfl⟩ i j hij hi
    simp [filling_leadingWedge_of_lt T₀ hij hi]
  · have hle_row : ∀ (i j : ℕ) (hij : (i, j) ∈ μ), i ≤ (S.filling i j hij).val := by
      intro i
      induction i with
      | zero => intro _ _; exact Nat.zero_le _
      | succ k ih =>
        intro j hij
        have hk : (k, j) ∈ μ := μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_succ k, le_rfl⟩) hij
        have h1 := ih j hk
        have h2 : (S.filling k j hk).val < (S.filling (k + 1) j hij).val :=
          S.filling_col_strict hk hij (Nat.lt_succ_self k)
        omega
    let T₀ : ColumnStrictFilling M (dropRows μ q) := ColumnStrictFilling.ofFilling
      (fun i j hij ↦ ⟨(S.filling (q + i) j (mem_dropRows.mp hij)).val - q, by
        have := (S.filling (q + i) j (mem_dropRows.mp hij)).isLt
        have := hle_row (q + i) j (mem_dropRows.mp hij); omega⟩)
      (fun {i₁ i₂ j} h₁ h₂ hlt ↦ by
        have := hle_row (q + i₁) j (mem_dropRows.mp h₁)
        have := hle_row (q + i₂) j (mem_dropRows.mp h₂)
        have hs : (S.filling (q + i₁) j (mem_dropRows.mp h₁)).val <
            (S.filling (q + i₂) j (mem_dropRows.mp h₂)).val :=
          S.filling_col_strict _ _ (by omega)
        exact Fin.mk_lt_mk.mpr (by omega))
    refine ⟨T₀, ColumnStrictFilling.ext fun i j hij ↦ ?_⟩
    by_cases hi : i < q
    · rw [filling_leadingWedge_of_lt _ _ hi]
      exact Fin.ext (hall i j hij hi).symm
    · have hsub : (i - q, j) ∈ dropRows μ q :=
        mem_dropRows.mpr (by rwa [Nat.add_sub_of_le (by omega)])
      have heq : q + (i - q) = i := Nat.add_sub_of_le (by omega)
      have h1 := filling_leadingWedge_add T₀ hsub
      simp only [heq] at h1
      rw [h1, ColumnStrictFilling.filling_ofFilling _ _]
      have hg := hle_row i j hij
      exact Fin.ext (by simp [heq]; omega)

end LeadingWedge

section BlockDiagOne

variable {R : Type*} [CommRing R] {q M n : ℕ} {μ : YoungDiagram}

/-- The `(q + M) × (q + n)` block-diagonal matrix `diag(1_q, y)`. -/
def blockDiagOne (q : ℕ) (y : Matrix (Fin M) (Fin n) R) :
    Matrix (Fin (q + M)) (Fin (q + n)) R :=
  (Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 y).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

@[simp]
theorem blockDiagOne_castAdd_castAdd (y : Matrix (Fin M) (Fin n) R) (a b : Fin q) :
    blockDiagOne q y (Fin.castAdd M a) (Fin.castAdd n b) = (1 : Matrix (Fin q) (Fin q) R) a b := by
  simp [blockDiagOne, ← finSumFinEquiv_apply_left]

@[simp]
theorem blockDiagOne_castAdd_natAdd (y : Matrix (Fin M) (Fin n) R) (a : Fin q) (b : Fin n) :
    blockDiagOne q y (Fin.castAdd M a) (Fin.natAdd q b) = 0 := by
  simp [blockDiagOne, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

@[simp]
theorem blockDiagOne_natAdd_castAdd (y : Matrix (Fin M) (Fin n) R) (a : Fin M) (b : Fin q) :
    blockDiagOne q y (Fin.natAdd q a) (Fin.castAdd n b) = 0 := by
  simp [blockDiagOne, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

@[simp]
theorem blockDiagOne_natAdd_natAdd (y : Matrix (Fin M) (Fin n) R) (a : Fin M) (b : Fin n) :
    blockDiagOne q y (Fin.natAdd q a) (Fin.natAdd q b) = y a b := by
  simp [blockDiagOne, ← finSumFinEquiv_apply_right]

/-- For a column `j` of height `μ.colLen j ≥ q`, evaluating the `j`-th column minor of
`leadingWedge q T₀` at `blockDiagOne q y` equals the `j`-th column minor of `T₀` at `y`. -/
theorem eval_columnMinor_blockDiagOne_leadingWedge (hμ : μ.colLen 0 ≤ q + n)
    (y : Matrix (Fin M) (Fin n) R) (T₀ : ColumnStrictFilling M (dropRows μ q))
    {j : ℕ} (hqj : q ≤ μ.colLen j) :
    eval (fun p ↦ blockDiagOne q y p.fst p.snd)
        (columnMinor R μ hμ (leadingWedge q T₀).filling j) =
      eval (fun p ↦ y p.fst p.snd)
        (columnMinor R (dropRows μ q) (by rw [colLen_dropRows]; omega) T₀.filling j) := by
  have hμq : (dropRows μ q).colLen 0 ≤ n := by rw [colLen_dropRows]; omega
  rw [columnMinor_def, columnMinor_def, ← aeval_eq_eval, ← aeval_eq_eval,
    aeval_mvPolynomialMinor, aeval_mvPolynomialMinor]
  let e : Fin (μ.colLen j) ≃ Fin q ⊕ Fin ((dropRows μ q).colLen j) :=
    (finCongr (by rw [colLen_dropRows]; omega)).trans finSumFinEquiv.symm
  rw [← Matrix.det_reindex_self e]
  have hblk : Matrix.reindex e e ((blockDiagOne q y).submatrix
      (fun i : Fin (μ.colLen j) ↦ (leadingWedge q T₀).filling i j
        (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ))) =
      Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0
        (y.submatrix (fun i : Fin ((dropRows μ q).colLen j) ↦
            T₀.filling i j (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))
          (Fin.castLE (((dropRows μ q).colLen_anti 0 j (Nat.zero_le j)).trans hμq))) := by
    ext (a | a) (b | b)
    · have ha : (e.symm (Sum.inl a)).val < q := by simp [e]
      have h1 : (⟨(e.symm (Sum.inl a)).val, ha⟩ : Fin q) = a := Fin.ext (by simp [e])
      have h2 : Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) (e.symm (Sum.inl b)) =
          Fin.castAdd n b := Fin.ext (by simp [e])
      simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₁,
        filling_leadingWedge_of_lt _ _ ha, h1, h2, blockDiagOne_castAdd_castAdd]
    · have ha : (e.symm (Sum.inl a)).val < q := by simp [e]
      have h2 : Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) (e.symm (Sum.inr b)) =
          Fin.natAdd q (Fin.castLE
            (((dropRows μ q).colLen_anti 0 j (Nat.zero_le j)).trans hμq) b) :=
        Fin.ext (by simp [e])
      simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply,
        filling_leadingWedge_of_lt _ _ ha, h2, blockDiagOne_castAdd_natAdd]
    · have h1 : (e.symm (Sum.inr a)).val = q + a.val := by simp [e]
      have h2 : Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) (e.symm (Sum.inl b)) =
          Fin.castAdd n b := Fin.ext (by simp [e])
      have ha : ((a : ℕ), j) ∈ dropRows μ q := YoungDiagram.mem_iff_lt_colLen.mpr a.isLt
      simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply,
        h1, filling_leadingWedge_add T₀ ha, h2, blockDiagOne_natAdd_castAdd]
    · have h1 : (e.symm (Sum.inr a)).val = q + a.val := by simp [e]
      have h2 : Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) (e.symm (Sum.inr b)) =
          Fin.natAdd q (Fin.castLE
            (((dropRows μ q).colLen_anti 0 j (Nat.zero_le j)).trans hμq) b) :=
        Fin.ext (by simp [e])
      have ha : ((a : ℕ), j) ∈ dropRows μ q := YoungDiagram.mem_iff_lt_colLen.mpr a.isLt
      simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₂,
        h1, filling_leadingWedge_add T₀ ha, h2, blockDiagOne_natAdd_natAdd]
  rw [hblk, det_fromBlocks_zero₂₁, det_one, one_mul]

/-- Evaluating the bideterminant of `leadingWedge q T₀` at `blockDiagOne q y` recovers the
bideterminant of `T₀` at `y`. -/
theorem eval_bideterminant_blockDiagOne_leadingWedge (hμ : μ.colLen 0 ≤ q + n)
    (y : Matrix (Fin M) (Fin n) R) (T₀ : ColumnStrictFilling M (dropRows μ q)) :
    eval (fun p ↦ blockDiagOne q y p.fst p.snd)
        (bideterminant R μ hμ (leadingWedge q T₀).filling) =
      eval (fun p ↦ y p.fst p.snd)
        (bideterminant R (dropRows μ q) (by rw [colLen_dropRows]; omega) T₀.filling) := by
  rw [bideterminant_eq_prod_range R (hK := le_rfl), bideterminant_eq_prod_range R (hK := le_rfl),
    map_prod, map_prod]
  have hle : (dropRows μ q).rowLen 0 ≤ μ.rowLen 0 := by
    rw [rowLen_dropRows]; exact μ.rowLen_anti 0 q (Nat.zero_le q)
  rw [← Finset.prod_range_mul_prod_Ico _ hle]
  have htail : ∏ j ∈ Finset.Ico ((dropRows μ q).rowLen 0) (μ.rowLen 0),
      eval (fun p ↦ blockDiagOne q y p.fst p.snd)
        (columnMinor R μ hμ (leadingWedge q T₀).filling j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hjq : μ.colLen j ≤ q := by
      have hnot : (0, j) ∉ dropRows μ q := by
        rw [YoungDiagram.mem_iff_lt_rowLen]; exact not_lt.mpr (Finset.mem_Ico.mp hj).left
      rw [mem_dropRows, YoungDiagram.mem_iff_lt_colLen] at hnot; omega
    rw [columnMinor_def, ← aeval_eq_eval, aeval_mvPolynomialMinor]
    have hsub : (blockDiagOne q y).submatrix
        (fun i : Fin (μ.colLen j) ↦ (leadingWedge q T₀).filling i j
          (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ)) = 1 := by
      ext a b
      have ha : (a : ℕ) < q := lt_of_lt_of_le a.isLt hjq
      have hb : (b : ℕ) < q := lt_of_lt_of_le b.isLt hjq
      have hcol : Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) b =
          Fin.castAdd n ⟨b, hb⟩ := Fin.ext rfl
      rw [submatrix_apply, filling_leadingWedge_of_lt _ _ ha, hcol, blockDiagOne_castAdd_castAdd,
        Matrix.one_apply, Matrix.one_apply]
      simp [Fin.ext_iff]
    rw [hsub, det_one]
  rw [htail, mul_one]
  refine Finset.prod_congr rfl fun j hj ↦ eval_columnMinor_blockDiagOne_leadingWedge hμ y T₀ ?_
  have hm : (0, j) ∈ dropRows μ q := YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj)
  have := YoungDiagram.mem_iff_lt_colLen.mp (mem_dropRows.mp hm)
  omega

/-- Evaluating the bideterminant of a column-strict filling `S` outside the range of
`leadingWedge q` at `blockDiagOne q y` gives `0`. -/
theorem eval_bideterminant_blockDiagOne_eq_zero (hμ : μ.colLen 0 ≤ q + n)
    (y : Matrix (Fin M) (Fin n) R) {S : ColumnStrictFilling (q + M) μ}
    (hS : S ∉ Set.range (leadingWedge (M := M) (μ := μ) q)) :
    eval (fun p ↦ blockDiagOne q y p.fst p.snd) (bideterminant R μ hμ S.filling) = 0 := by
  classical
  rw [mem_range_leadingWedge_iff] at hS
  push Not at hS
  rcases hS with ⟨i₀, j, hi₀, hi₀q, hne⟩
  rw [bideterminant_eq_prod_range R (hK := le_rfl), map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr
    (YoungDiagram.snd_lt_of_rowLen_zero_le_of_mem le_rfl hi₀)) ?_
  rw [columnMinor_def, ← aeval_eq_eval, aeval_mvPolynomialMinor]
  have hex : ∃ a : ℕ, ∃ ha : a < μ.colLen j, a < q ∧
      (S.filling a j (YoungDiagram.mem_iff_lt_colLen.mpr ha)).val ≠ a :=
    ⟨i₀, YoungDiagram.mem_iff_lt_colLen.mp hi₀, hi₀q, hne⟩
  let a₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨ha₀, ha₀q, ha₀ne⟩
  refine Matrix.det_eq_zero_of_column_eq_zero ⟨a₀, ha₀⟩ fun r ↦ ?_
  rw [submatrix_apply, (Fin.ext rfl :
      Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) ⟨a₀, ha₀⟩ =
        Fin.castAdd n ⟨a₀, ha₀q⟩)]
  have hmono : StrictMono fun a : Fin (μ.colLen j) ↦
      (S.filling a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt)).val :=
    fun a b hab ↦ S.filling_col_strict _ _ hab
  have hrne : (S.filling r j (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt)).val ≠ a₀ := by
    by_cases hlt : r.val < a₀
    · have hmin := Nat.find_min hex hlt
      push Not at hmin; have := hmin r.isLt (lt_trans hlt ha₀q); omega
    · have ha₀_le : ∀ k (hk : k < μ.colLen j),
          k ≤ (S.filling k j (YoungDiagram.mem_iff_lt_colLen.mpr hk)).val := fun k ↦ by
        induction k with
        | zero => exact fun _ ↦ Nat.zero_le _
        | succ m ih => exact fun hm ↦ Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm))
            (S.filling_col_strict (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_succ_lt hm))
              (YoungDiagram.mem_iff_lt_colLen.mpr hm) (Nat.lt_succ_self m)))
      have ha₀lt := lt_of_le_of_ne (ha₀_le a₀ ha₀) ha₀ne.symm
      have hle := hmono.monotone (a := ⟨a₀, ha₀⟩) (b := r) (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hlt))
      exact ne_of_gt (lt_of_lt_of_le ha₀lt hle)
  by_cases hltq : (S.filling r j (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt)).val < q
  · rw [(Fin.ext rfl : S.filling r j (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt) =
        Fin.castAdd M ⟨_, hltq⟩), blockDiagOne_castAdd_castAdd,
      Matrix.one_apply_ne (by simp [Fin.ext_iff, hrne])]
  · have hrow : S.filling r j (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt) =
        Fin.natAdd q ⟨(S.filling r j _).val - q, by
          have := (S.filling r j (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt)).isLt; omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hrow, blockDiagOne_natAdd_castAdd]

end BlockDiagOne

section LeadingWedgeMatrix

variable {R : Type*} [CommRing R] {q M n : ℕ} {μ : YoungDiagram}

/-- The indicator matrix `Λ♭` sending each basis tensor `T₀` of `dropRows μ q` in `M` letters to
`leadingWedge q T₀` of `μ` in `q + M` letters. -/
def leadingWedgeMatrix (R : Type*) [CommRing R] (q M : ℕ) (μ : YoungDiagram)
    [DecidableEq (ColumnStrictFilling (q + M) μ)] :
    Matrix (ColumnStrictFilling (q + M) μ) (ColumnStrictFilling M (dropRows μ q)) R :=
  Matrix.of fun S T₀ ↦ if S = leadingWedge q T₀ then 1 else 0

@[simp]
theorem leadingWedgeMatrix_apply [DecidableEq (ColumnStrictFilling (q + M) μ)]
    (S : ColumnStrictFilling (q + M) μ) (T₀ : ColumnStrictFilling M (dropRows μ q)) :
    leadingWedgeMatrix R q M μ S T₀ = if S = leadingWedge q T₀ then 1 else 0 :=
  (rfl)

theorem leadingWedgeMatrix_map {S : Type*} [CommRing S] (φ : R →+* S)
    [DecidableEq (ColumnStrictFilling (q + M) μ)] :
    (leadingWedgeMatrix R q M μ).map φ = leadingWedgeMatrix S q M μ := by
  ext T U
  by_cases h : T = leadingWedge q U <;> simp [h]

/-- **Evaluation compatibility of `leadingWedgeMatrix`:** for every commutative ring `R` and every
`M × n` matrix `y`, `Λ♭ *ᵥ (ι_{μ♭} *ᵥ ev_y) = ι_μ *ᵥ ev_{diag(1_q, y)}`. -/
theorem leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector
    [DecidableEq (ColumnStrictFilling (q + M) μ)] (hμ : μ.colLen 0 ≤ q + n)
    (y : Matrix (Fin M) (Fin n) R) :
    leadingWedgeMatrix R q M μ *ᵥ
        (tensorEmbedding R M (dropRows μ q) *ᵥ
          evalVector (dropRows μ q) (by rw [colLen_dropRows]; omega) y) =
      tensorEmbedding R (q + M) μ *ᵥ evalVector μ hμ (blockDiagOne q y) := by
  ext S
  rw [tensorEmbedding_mulVec_evalVector_apply, mulVec, dotProduct]
  by_cases hS : S ∈ Set.range (leadingWedge (M := M) (μ := μ) q)
  · rcases hS with ⟨T₀, rfl⟩
    rw [Finset.sum_eq_single T₀
      (fun T _ hT ↦ by simp [leadingWedge_injective.ne hT.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [leadingWedgeMatrix_apply, ↓reduceIte, one_mul,
      tensorEmbedding_mulVec_evalVector_apply]
    exact (eval_bideterminant_blockDiagOne_leadingWedge hμ y T₀).symm
  · rw [eval_bideterminant_blockDiagOne_eq_zero hμ y hS]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    have hne : S ≠ leadingWedge q T := fun heq ↦ hS ⟨T, heq.symm⟩
    simp [hne]

/-- **Tensor-image preservation:** over every commutative ring `R`, `leadingWedgeMatrix` maps the
image of the tensor embedding of `dropRows μ q` into that of `μ`. -/
theorem exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrix
    [DecidableEq (ColumnStrictFilling (q + M) μ)] (ζ : BoundedSSYT M (dropRows μ q) → R) :
    ∃ η : BoundedSSYT (q + M) μ → R,
      tensorEmbedding R (q + M) μ *ᵥ η =
        leadingWedgeMatrix R q M μ *ᵥ (tensorEmbedding R M (dropRows μ q) *ᵥ ζ) := by
  classical
  let L (S : Type) [CommRing S] :
      Matrix (BoundedSSYT (q + M) μ) (ColumnStrictFilling (q + M) μ) S :=
    Matrix.of fun U T ↦ if T = ColumnStrictFilling.ofBoundedSSYT U then 1 else 0
  have hL_left (S : Type) [CommRing S] : L S * tensorEmbedding S (q + M) μ = 1 := by
    ext U V
    rw [Matrix.mul_apply, Finset.sum_eq_single (ColumnStrictFilling.ofBoundedSSYT U)
      (fun T _ hT ↦ by simp [L, hT]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simpa [L, Matrix.submatrix_apply] using congrFun (congrFun
      (submatrix_tensorEmbedding_ofBoundedSSYT (R := S) (N := q + M) (μ := μ)) U) V
  let Φ : Matrix (BoundedSSYT (q + M) μ) (BoundedSSYT M (dropRows μ q)) ℤ :=
    L ℤ * leadingWedgeMatrix ℤ q M μ * tensorEmbedding ℤ M (dropRows μ q)
  have hQ : tensorEmbedding ℚ (q + M) μ * Φ.map (Int.castRingHom ℚ) =
      leadingWedgeMatrix ℚ q M μ * tensorEmbedding ℚ M (dropRows μ q) := by
    have hLQ : (L ℤ).map (Int.castRingHom ℚ) = L ℚ := by
      ext U T; by_cases h : T = ColumnStrictFilling.ofBoundedSSYT U <;> simp [L, h]
    simp only [Φ, Matrix.map_mul, hLQ, leadingWedgeMatrix_map, tensorEmbedding_map]
    have hspan := span_range_evalVector_eq_top (K := ℚ) (N := M) (n := μ.colLen 0) (dropRows μ q)
      (by rw [colLen_dropRows]; omega) (s := fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ)
      (g := 1) one_ne_zero
    have heq : (tensorEmbedding ℚ (q + M) μ *
        (L ℚ * leadingWedgeMatrix ℚ q M μ * tensorEmbedding ℚ M (dropRows μ q))).mulVecLin =
        (leadingWedgeMatrix ℚ q M μ * tensorEmbedding ℚ M (dropRows μ q)).mulVecLin := by
      refine LinearMap.ext_on_range hspan fun x ↦ ?_
      simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
      rw [leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector (by omega),
        Matrix.mulVec_mulVec (M := L ℚ), hL_left ℚ, Matrix.one_mulVec]
    ext S U
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply] using congrFun (LinearMap.congr_fun heq (Pi.single U 1)) S
  have hZ : tensorEmbedding ℤ (q + M) μ * Φ =
      leadingWedgeMatrix ℤ q M μ * tensorEmbedding ℤ M (dropRows μ q) := by
    ext S U; apply Int.cast_injective (α := ℚ)
    have h := congrFun (congrFun hQ S) U
    rw [← tensorEmbedding_map (Int.castRingHom ℚ) (N := q + M),
      ← tensorEmbedding_map (Int.castRingHom ℚ) (N := M),
      ← leadingWedgeMatrix_map (Int.castRingHom ℚ), ← Matrix.map_mul, ← Matrix.map_mul,
      Matrix.map_apply, Matrix.map_apply] at h
    simpa using h
  refine ⟨Φ.map (Int.castRingHom R) *ᵥ ζ, ?_⟩
  have hR := congrArg (Matrix.map · (Int.castRingHom R)) hZ
  simp only [Matrix.map_mul, tensorEmbedding_map, leadingWedgeMatrix_map] at hR
  rw [Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec]

end LeadingWedgeMatrix

end TauCeti.DualWeylModule
