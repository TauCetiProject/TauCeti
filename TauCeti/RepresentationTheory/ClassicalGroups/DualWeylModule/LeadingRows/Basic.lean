/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Data.Fin.Cast

/-!
# Leading-row fillings of a Young diagram and the Levi-summand lift

Removing the first `q` rows from a Young diagram `μ` produces `μ.dropRows q`
(`YoungDiagram.dropRows`). Given a column-strict filling `T₀` of `μ.dropRows q` in `M` letters,
`ColumnStrictFilling.leadingWedge q T₀` prepends the leading letters `0, …, q - 1` (truncated to
`0, …, μ.colLen j - 1` in columns of height `< q`) and shifts the entries of `T₀` by `q`, giving
a column-strict filling of `μ` in `q + M` letters.

The matrix `leadingWedgeMatrix R q M μ` sends each basis tensor `T₀` to
`ColumnStrictFilling.leadingWedge q T₀`. Evaluated on block-diagonal matrices
`Matrix.fromBlocksOne q y = diag(1_q, y)`, the bideterminants of column-strict fillings vanish
outside the range of `leadingWedge q` and restrict to the bideterminants of `μ.dropRows q` on the
range. Consequently, `leadingWedgeMatrix` intertwines the evaluation vectors `evalVector` of `y`
and `Matrix.fromBlocksOne q y` under `tensorEmbedding`, and maps the image of
`tensorEmbedding R M (μ.dropRows q)` into the image of `tensorEmbedding R (q + M) μ` over every
commutative ring `R`.

## Main definitions

* `TauCeti.DualWeylModule.leadingWedgeMatrix R q M μ`: the indicator matrix sending each basis
  tensor `T₀` of `μ.dropRows q` to `ColumnStrictFilling.leadingWedge q T₀`.
* `TauCeti.DualWeylModule.leadingWedgePi`: the corresponding lift on tuples of fillings for a
  finite family of places `τ : Φ` with independent row cutoffs `q τ`.

## Main results

* `TauCeti.DualWeylModule.leadingWedgeMatrix_mulVec_leadingWedge`,
  `TauCeti.DualWeylModule.leadingWedgeMatrix_mulVec_of_notMem_range`, and
  `TauCeti.DualWeylModule.kroneckerPi_leadingWedgeMatrix_apply`: action of `leadingWedgeMatrix` on
  vectors and indicator entries of its Kronecker product `Matrix.kroneckerPi`.
* `TauCeti.DualWeylModule.eval_columnMinor_fromBlocks_leadingWedge`,
  `TauCeti.DualWeylModule.eval_bideterminant_fromBlocks_leadingWedge`,
  `TauCeti.DualWeylModule.eval_bideterminant_fromBlocksOne_leadingWedge`, and
  `TauCeti.DualWeylModule.eval_bideterminant_fromBlocksOne_eq_zero`: Schur-complement evaluation of
  column-strict bideterminants at block matrices `fromBlocks A B C D` (with `[Invertible A]`) and
  specialization to `Matrix.fromBlocksOne q y`.
* `TauCeti.DualWeylModule.leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector` and
  `TauCeti.DualWeylModule.kroneckerPi_leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector`:
  evaluation compatibility for one place and for a finite family of places with independent cutoffs
  `q τ`, over every commutative ring `R`.
* `TauCeti.DualWeylModule.tensorEmbedding_mul_submatrix_leadingWedgeMatrix`,
  `TauCeti.DualWeylModule.exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrix`, and
  `TauCeti.DualWeylModule.exists_kroneckerPi_tensorEmbedding_mulVec_eq`: matrix intertwining
  identity and tensor-image preservation for one place and for a finite family of places with
  independent cutoffs `q τ`, over every commutative ring `R`.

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

namespace TauCeti.DualWeylModule

open MvPolynomial Matrix Finset ColumnStrictFilling

section LeadingWedgeMatrixBasic

variable {R : Type*} [Zero R] [One R] {q M : ℕ} {μ : YoungDiagram}

/-- The indicator matrix sending each basis tensor `T₀` of `μ.dropRows q` in `M` letters to
`leadingWedge q T₀` of `μ` in `q + M` letters. -/
def leadingWedgeMatrix (R : Type*) [Zero R] [One R] (q M : ℕ) (μ : YoungDiagram)
    [DecidableEq (ColumnStrictFilling (q + M) μ)] :
    Matrix (ColumnStrictFilling (q + M) μ) (ColumnStrictFilling M (μ.dropRows q)) R :=
  Matrix.of fun S T₀ ↦ if S = leadingWedge q T₀ then 1 else 0

@[simp]
theorem leadingWedgeMatrix_apply [DecidableEq (ColumnStrictFilling (q + M) μ)]
    (S : ColumnStrictFilling (q + M) μ) (T₀ : ColumnStrictFilling M (μ.dropRows q)) :
    leadingWedgeMatrix R q M μ S T₀ = if S = leadingWedge q T₀ then 1 else 0 :=
  (rfl)

end LeadingWedgeMatrixBasic

section LeadingWedgeMatrixSemiring

variable {R : Type*} [Semiring R] {q M : ℕ} {μ : YoungDiagram}

theorem leadingWedgeMatrix_map {S : Type*} [Semiring S] (φ : R →+* S)
    [DecidableEq (ColumnStrictFilling (q + M) μ)] :
    (leadingWedgeMatrix R q M μ).map φ = leadingWedgeMatrix S q M μ := by
  ext T U
  by_cases h : T = leadingWedge q U <;> simp [h]

@[simp]
theorem leadingWedgeMatrix_mulVec_leadingWedge [DecidableEq (ColumnStrictFilling (q + M) μ)]
    (v : ColumnStrictFilling M (μ.dropRows q) → R) (T₀ : ColumnStrictFilling M (μ.dropRows q)) :
    (leadingWedgeMatrix R q M μ *ᵥ v) (leadingWedge q T₀) = v T₀ := by
  rw [mulVec, dotProduct, Finset.sum_eq_single T₀
    (fun T _ hT ↦ by simp [leadingWedge_injective.ne hT.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

@[simp]
theorem leadingWedgeMatrix_mulVec_of_notMem_range [DecidableEq (ColumnStrictFilling (q + M) μ)]
    (v : ColumnStrictFilling M (μ.dropRows q) → R) {S : ColumnStrictFilling (q + M) μ}
    (hS : S ∉ Set.range (leadingWedge (M := M) (μ := μ) q)) :
    (leadingWedgeMatrix R q M μ *ᵥ v) S = 0 := by
  rw [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  have hne : S ≠ leadingWedge q T := fun heq ↦ hS ⟨T, heq.symm⟩
  simp [hne]

end LeadingWedgeMatrixSemiring

section Evaluation

variable {R : Type*} [CommRing R] {q M n : ℕ} {μ : YoungDiagram}

/-- **Per-column Schur-complement evaluation of `leadingWedge q T₀`.** At a block matrix
`X = (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm` with `[Invertible A]`,
the `j`-th column minor of `leadingWedge q T₀` evaluates to the leading minor of `A` (when
`μ.colLen j ≤ q`) or `A.det` times the `j`-th column minor of `T₀` at `D - C * ⅟A * B`. -/
theorem eval_columnMinor_fromBlocks_leadingWedge (hμ : μ.colLen 0 ≤ q + n)
    (A : Matrix (Fin q) (Fin q) R) [Invertible A] (B : Matrix (Fin q) (Fin n) R)
    (C : Matrix (Fin M) (Fin q) R) (D : Matrix (Fin M) (Fin n) R)
    (T₀ : ColumnStrictFilling M (μ.dropRows q)) (j : ℕ) :
    eval (fun p ↦ (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
          p.fst p.snd)
        (columnMinor R μ hμ (leadingWedge q T₀).filling j) =
      (if h : μ.colLen j ≤ q then (A.submatrix (Fin.castLE h) (Fin.castLE h)).det else A.det) *
      eval (fun p ↦ (D - C * ⅟A * B) p.fst p.snd)
        (columnMinor R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ) T₀.filling j) := by
  let X := (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hμq := YoungDiagram.colLen_dropRows_le hμ
  have hjμ := (μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ
  by_cases hqj : μ.colLen j ≤ q
  · have h0 : (μ.dropRows q).colLen j = 0 := by rw [YoungDiagram.colLen_dropRows]; omega
    have : IsEmpty (Fin ((μ.dropRows q).colLen j)) := by rw [h0]; infer_instance
    have hdet0 : eval (fun p ↦ (D - C * ⅟A * B) p.fst p.snd)
        (columnMinor R (μ.dropRows q) hμq T₀.filling j) = 1 := by
      rw [eval_columnMinor]; exact Matrix.det_isEmpty
    simp only [hqj, ↓reduceDIte, hdet0, mul_one, eval_columnMinor]
    congr 1; ext a b
    have hcol : Fin.castLE hjμ b = Fin.castAdd n (Fin.castLE hqj b) := Fin.ext rfl
    have hrow : (⟨(a : ℕ), lt_of_lt_of_le (lt_of_lt_of_le a.isLt hqj) (Nat.le_add_right q M)⟩ :
        Fin (q + M)) = Fin.castAdd M (Fin.castLE hqj a) := Fin.ext rfl
    simp [filling_leadingWedge_of_lt _ _ (lt_of_lt_of_le a.isLt hqj), hcol, hrow]
  · simp only [hqj, ↓reduceDIte, eval_columnMinor]
    let e : Fin (μ.colLen j) ≃ Fin q ⊕ Fin ((μ.dropRows q).colLen j) :=
      (finCongr (by rw [YoungDiagram.colLen_dropRows]; omega)).trans finSumFinEquiv.symm
    rw [← Matrix.det_reindex_self e]
    let r (i : Fin ((μ.dropRows q).colLen j)) : Fin M :=
      T₀.filling i j (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)
    let c := Fin.castLE (((μ.dropRows q).colLen_anti 0 j (Nat.zero_le j)).trans hμq)
    have hblk : Matrix.reindex e e (X.submatrix
        (fun i : Fin (μ.colLen j) ↦ (leadingWedge q T₀).filling i j
          (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)) (Fin.castLE hjμ)) =
        Matrix.fromBlocks A (B.submatrix id c) (C.submatrix r id) (D.submatrix r c) := by
      have hrow_inl (a : Fin q) : (leadingWedge q T₀).filling (e.symm (Sum.inl a)).val j
          (YoungDiagram.mem_iff_lt_colLen.mpr (e.symm (Sum.inl a)).isLt) = Fin.castAdd M a := by
        rw [filling_leadingWedge_of_lt _ _ (by simp [e])]; exact Fin.ext (by simp [e])
      have hrow_inr (a : Fin ((μ.dropRows q).colLen j)) :
          (leadingWedge q T₀).filling (e.symm (Sum.inr a)).val j
            (YoungDiagram.mem_iff_lt_colLen.mpr (e.symm (Sum.inr a)).isLt) =
            Fin.natAdd q (r a) := by
        have h1 : (e.symm (Sum.inr a)).val = q + a.val := by simp [e]
        simp [h1, filling_leadingWedge_add T₀ (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt), r]
      have hc_inl (b : Fin q) : Fin.castLE hjμ (e.symm (Sum.inl b)) = Fin.castAdd n b :=
        Fin.ext (by simp [e])
      have hc_inr (b : Fin ((μ.dropRows q).colLen j)) :
          Fin.castLE hjμ (e.symm (Sum.inr b)) = Fin.natAdd q (c b) := Fin.ext (by simp [e, c])
      ext (a | a) (b | b)
      · simp [X, hrow_inl, hc_inl]
      · simp [X, hrow_inl, hc_inr]
      · simp [X, hrow_inr, hc_inl]
      · simp [X, hrow_inr, hc_inr]
    rw [hblk, Matrix.det_fromBlocks₁₁]
    refine congrArg (A.det * ·) (congrArg Matrix.det ?_)
    ext a b
    simp [Matrix.mul_apply, r, c]

/-- **Schur-complement evaluation of `leadingWedge q T₀`.** At a block matrix
`X = (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm` with `[Invertible A]`,
evaluating `bideterminant R μ hμ (leadingWedge q T₀).filling` yields the bideterminant of `T₀` at
the Schur complement `D - C * ⅟A * B`, multiplied by a product of leading minors of `A` independent
of `T₀`. -/
theorem eval_bideterminant_fromBlocks_leadingWedge (hμ : μ.colLen 0 ≤ q + n)
    (A : Matrix (Fin q) (Fin q) R) [Invertible A] (B : Matrix (Fin q) (Fin n) R)
    (C : Matrix (Fin M) (Fin q) R) (D : Matrix (Fin M) (Fin n) R)
    (T₀ : ColumnStrictFilling M (μ.dropRows q)) :
    eval (fun p ↦ (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
          p.fst p.snd)
        (bideterminant R μ hμ (leadingWedge q T₀).filling) =
      (∏ j ∈ range (μ.rowLen 0),
        if h : μ.colLen j ≤ q then (A.submatrix (Fin.castLE h) (Fin.castLE h)).det else A.det) *
      eval (fun p ↦ (D - C * ⅟A * B) p.fst p.snd)
        (bideterminant R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ) T₀.filling) := by
  have hle : (μ.dropRows q).rowLen 0 ≤ μ.rowLen 0 := by
    rw [YoungDiagram.rowLen_dropRows]; exact μ.rowLen_anti 0 q (Nat.zero_le q)
  rw [bideterminant_eq_prod_range R μ hμ _ le_rfl,
    bideterminant_eq_prod_range R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ) _ hle,
    map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦
    eval_columnMinor_fromBlocks_leadingWedge hμ A B C D T₀ j

/-- For every column `j`, evaluating the `j`-th column minor of `leadingWedge q T₀` at
`Matrix.fromBlocksOne q y` equals the `j`-th column minor of `T₀` at `y`. -/
theorem eval_columnMinor_fromBlocksOne_leadingWedge (hμ : μ.colLen 0 ≤ q + n)
    (y : Matrix (Fin M) (Fin n) R) (T₀ : ColumnStrictFilling M (μ.dropRows q)) (j : ℕ) :
    eval (fun p ↦ fromBlocksOne q y p.fst p.snd)
        (columnMinor R μ hμ (leadingWedge q T₀).filling j) =
      eval (fun p ↦ y p.fst p.snd)
        (columnMinor R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ) T₀.filling j) := by
  have h1 : (fun p : Fin (q + M) × Fin (q + n) ↦ fromBlocksOne q y p.fst p.snd) =
      fun p ↦ (fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 y).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm p.fst p.snd := by
    funext ⟨i, k⟩
    rcases finSumFinEquiv.surjective i with ⟨i' | i', rfl⟩ <;>
      rcases finSumFinEquiv.surjective k with ⟨k' | k', rfl⟩ <;>
      simp [fromBlocksOne_castAdd_castAdd, fromBlocksOne_castAdd_natAdd,
        fromBlocksOne_natAdd_castAdd, fromBlocksOne_natAdd_natAdd]
  let : Invertible (1 : Matrix (Fin q) (Fin q) R) := invertibleOne
  rw [h1, eval_columnMinor_fromBlocks_leadingWedge hμ 1 0 0 y T₀ j]
  have hpref : (if h : μ.colLen j ≤ q then
      ((1 : Matrix (Fin q) (Fin q) R).submatrix (Fin.castLE h) (Fin.castLE h)).det
      else (1 : Matrix (Fin q) (Fin q) R).det) = 1 := by
    split_ifs with h
    · have : (1 : Matrix (Fin q) (Fin q) R).submatrix (Fin.castLE h) (Fin.castLE h) = 1 := by
        ext a b; simp [Matrix.one_apply, Fin.ext_iff]
      rw [this, det_one]
    · exact det_one
  rw [hpref]
  simp

/-- Evaluating the bideterminant of `leadingWedge q T₀` at `Matrix.fromBlocksOne q y` recovers the
bideterminant of `T₀` at `y`. -/
theorem eval_bideterminant_fromBlocksOne_leadingWedge (hμ : μ.colLen 0 ≤ q + n)
    (y : Matrix (Fin M) (Fin n) R) (T₀ : ColumnStrictFilling M (μ.dropRows q)) :
    eval (fun p ↦ fromBlocksOne q y p.fst p.snd)
        (bideterminant R μ hμ (leadingWedge q T₀).filling) =
      eval (fun p ↦ y p.fst p.snd)
        (bideterminant R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ) T₀.filling) := by
  have hle : (μ.dropRows q).rowLen 0 ≤ μ.rowLen 0 := by
    rw [YoungDiagram.rowLen_dropRows]; exact μ.rowLen_anti 0 q (Nat.zero_le q)
  rw [bideterminant_eq_prod_range R (hK := le_rfl), bideterminant_eq_prod_range R (hK := hle),
    map_prod, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ eval_columnMinor_fromBlocksOne_leadingWedge hμ y T₀ j

/-- Evaluating the bideterminant of a column-strict filling `S` outside the range of
`leadingWedge q` at `Matrix.fromBlocksOne q y` gives `0`. -/
theorem eval_bideterminant_fromBlocksOne_eq_zero (hμ : μ.colLen 0 ≤ q + n)
    (y : Matrix (Fin M) (Fin n) R) {S : ColumnStrictFilling (q + M) μ}
    (hS : S ∉ Set.range (leadingWedge (M := M) (μ := μ) q)) :
    eval (fun p ↦ fromBlocksOne q y p.fst p.snd) (bideterminant R μ hμ S.filling) = 0 := by
  classical
  -- Pick the smallest row `a₀ < q` in a column where `S` fails to hold its row index;
  -- column `a₀` of the corresponding column minor is identically zero.
  rw [mem_range_leadingWedge_iff] at hS
  push Not at hS
  rcases hS with ⟨i₀, j, hi₀, hi₀q, hne⟩
  rw [bideterminant_eq_prod_range R (hK := le_rfl), map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr
    (YoungDiagram.snd_lt_of_rowLen_zero_le_of_mem le_rfl hi₀)) ?_
  rw [eval_columnMinor]
  have hex : ∃ a : ℕ, ∃ ha : a < μ.colLen j, a < q ∧
      (S.filling a j (YoungDiagram.mem_iff_lt_colLen.mpr ha)).val ≠ a :=
    ⟨i₀, YoungDiagram.mem_iff_lt_colLen.mp hi₀, hi₀q, hne⟩
  let a₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨ha₀, ha₀q, ha₀ne⟩
  refine Matrix.det_eq_zero_of_column_eq_zero ⟨a₀, ha₀⟩ fun r ↦ ?_
  rw [submatrix_apply,
    Fin.castLE_eq_castAdd ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) ⟨a₀, ha₀q⟩ ha₀]
  have hmono : StrictMono fun a : Fin (μ.colLen j) ↦
      (S.filling a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt)).val :=
    fun a b hab ↦ S.filling_col_strict _ _ hab
  have hrne : (S.filling r j (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt)).val ≠ a₀ := by
    by_cases hlt : r.val < a₀
    · have hmin := Nat.find_min hex hlt
      push Not at hmin; have := hmin r.isLt (lt_trans hlt ha₀q); omega
    · have ha₀lt := lt_of_le_of_ne
        (S.le_val_filling (YoungDiagram.mem_iff_lt_colLen.mpr ha₀)) ha₀ne.symm
      have hle := hmono.monotone (a := ⟨a₀, ha₀⟩) (b := r) (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hlt))
      exact ne_of_gt (lt_of_lt_of_le ha₀lt hle)
  have hne : S.filling r j (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt) ≠
      Fin.castAdd M ⟨a₀, ha₀q⟩ := fun heq ↦ hrne (congrArg Fin.val heq)
  rw [fromBlocksOne_apply_castAdd]
  simp only [hne, ↓reduceIte]

/-- **Evaluation compatibility of `leadingWedgeMatrix`:** for every commutative ring `R` and every
`M × n` matrix `y`,
`leadingWedgeMatrix R q M μ *ᵥ (tensorEmbedding R M (μ.dropRows q) *ᵥ evalVector _ _ y) =
  tensorEmbedding R (q + M) μ *ᵥ evalVector μ hμ (Matrix.fromBlocksOne q y)`. -/
theorem leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector
    [DecidableEq (ColumnStrictFilling (q + M) μ)] (hμ : μ.colLen 0 ≤ q + n)
    (y : Matrix (Fin M) (Fin n) R) :
    leadingWedgeMatrix R q M μ *ᵥ
        (tensorEmbedding R M (μ.dropRows q) *ᵥ
          evalVector (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ) y) =
      tensorEmbedding R (q + M) μ *ᵥ evalVector μ hμ (fromBlocksOne q y) := by
  ext S
  rw [tensorEmbedding_mulVec_evalVector_apply]
  by_cases hS : S ∈ Set.range (leadingWedge (M := M) (μ := μ) q)
  · rcases hS with ⟨T₀, rfl⟩
    rw [leadingWedgeMatrix_mulVec_leadingWedge, tensorEmbedding_mulVec_evalVector_apply]
    exact (eval_bideterminant_fromBlocksOne_leadingWedge hμ y T₀).symm
  · rw [leadingWedgeMatrix_mulVec_of_notMem_range _ hS,
      eval_bideterminant_fromBlocksOne_eq_zero hμ y hS]

/-- **Matrix intertwining for `leadingWedgeMatrix`:** over every commutative ring `R`, the SSYT
submatrix of `leadingWedgeMatrix R q M μ * tensorEmbedding R M (μ.dropRows q)` intertwines
`tensorEmbedding R (q + M) μ` with
`leadingWedgeMatrix R q M μ * tensorEmbedding R M (μ.dropRows q)`. -/
theorem tensorEmbedding_mul_submatrix_leadingWedgeMatrix
    [DecidableEq (ColumnStrictFilling (q + M) μ)] :
    tensorEmbedding R (q + M) μ *
        (leadingWedgeMatrix R q M μ * tensorEmbedding R M (μ.dropRows q)).submatrix
          ofBoundedSSYT id =
      leadingWedgeMatrix R q M μ * tensorEmbedding R M (μ.dropRows q) := by
  classical
  -- 1. Build the candidate integer matrix `Φ` from the SSYT rows of `leadingWedgeMatrix * ι`.
  let Φ : Matrix (BoundedSSYT (q + M) μ) (BoundedSSYT M (μ.dropRows q)) ℤ :=
    (leadingWedgeMatrix ℤ q M μ * tensorEmbedding ℤ M (μ.dropRows q)).submatrix ofBoundedSSYT id
  -- 2. Verify `tensorEmbedding * Φ = leadingWedgeMatrix * tensorEmbedding` over `ℚ` by density
  --    of evaluation vectors.
  have hQ : tensorEmbedding ℚ (q + M) μ * Φ.map (Int.castRingHom ℚ) =
      leadingWedgeMatrix ℚ q M μ * tensorEmbedding ℚ M (μ.dropRows q) := by
    have hspan := span_range_evalVector_eq_top (K := ℚ) (N := M) (n := μ.colLen 0) (μ.dropRows q)
      (YoungDiagram.colLen_dropRows_le (Nat.le_add_left _ _)) (s := fun _ ↦ Set.univ)
      (fun _ ↦ Set.infinite_univ) (g := 1) one_ne_zero
    refine Matrix.mulVecLin_injective (LinearMap.ext_on_range hspan fun x ↦ ?_)
    simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    have hΦQ : Φ.map (Int.castRingHom ℚ) =
        (leadingWedgeMatrix ℚ q M μ * tensorEmbedding ℚ M (μ.dropRows q)).submatrix
          ofBoundedSSYT id := by
      rw [← leadingWedgeMatrix_map (Int.castRingHom ℚ),
        ← tensorEmbedding_map (Int.castRingHom ℚ), ← Matrix.map_mul, ← Matrix.submatrix_map]
    have h1 := Matrix.submatrix_mulVec_equiv
      (leadingWedgeMatrix ℚ q M μ * tensorEmbedding ℚ M (μ.dropRows q))
      (evalVector (μ.dropRows q) (YoungDiagram.colLen_dropRows_le (Nat.le_add_left _ _))
        (Matrix.of fun a b ↦ x.val (a, b)))
      ofBoundedSSYT (Equiv.refl _)
    simp only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id, ← Matrix.mulVec_mulVec] at h1
    rw [hΦQ, h1, leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector (by omega)]
    have hrec := Matrix.submatrix_mulVec_equiv (tensorEmbedding ℚ (q + M) μ)
      (evalVector μ (by omega) (fromBlocksOne q (Matrix.of fun a b ↦ x.val (a, b))))
      ofBoundedSSYT (Equiv.refl _)
    simp only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id,
      submatrix_tensorEmbedding_ofBoundedSSYT, Matrix.one_mulVec] at hrec
    rw [← hrec]
  -- 3. Descend from `ℚ` to `ℤ` via `Int.cast_injective`, then base-change to `R`.
  have hZ : tensorEmbedding ℤ (q + M) μ * Φ =
      leadingWedgeMatrix ℤ q M μ * tensorEmbedding ℤ M (μ.dropRows q) := by
    ext S U
    apply Int.cast_injective (α := ℚ)
    have h := congrFun (congrFun hQ S) U
    rw [← tensorEmbedding_map (Int.castRingHom ℚ) (N := q + M),
      ← tensorEmbedding_map (Int.castRingHom ℚ) (N := M),
      ← leadingWedgeMatrix_map (Int.castRingHom ℚ), ← Matrix.map_mul, ← Matrix.map_mul,
      Matrix.map_apply, Matrix.map_apply] at h
    simpa using h
  have hR := congrArg (Matrix.map · (Int.castRingHom R)) hZ
  simpa only [Φ, Matrix.map_mul, ← Matrix.submatrix_map, tensorEmbedding_map,
    leadingWedgeMatrix_map] using hR

/-- **Tensor-image preservation:** over every commutative ring `R`, `leadingWedgeMatrix R q M μ`
maps the image of `tensorEmbedding R M (μ.dropRows q)` into the image of
`tensorEmbedding R (q + M) μ`. -/
theorem exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrix
    [DecidableEq (ColumnStrictFilling (q + M) μ)] (ζ : BoundedSSYT M (μ.dropRows q) → R) :
    ∃ η : BoundedSSYT (q + M) μ → R,
      tensorEmbedding R (q + M) μ *ᵥ η =
        leadingWedgeMatrix R q M μ *ᵥ (tensorEmbedding R M (μ.dropRows q) *ᵥ ζ) :=
  ⟨(leadingWedgeMatrix R q M μ * tensorEmbedding R M (μ.dropRows q)).submatrix
      ofBoundedSSYT id *ᵥ ζ, by
    rw [Matrix.mulVec_mulVec, tensorEmbedding_mul_submatrix_leadingWedgeMatrix,
      ← Matrix.mulVec_mulVec]⟩

end Evaluation

section MultiPlace

variable {Φ : Type*} {q M n : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- Lifting a family of column-strict fillings of `(μ τ).dropRows (q τ)` by inserting the first
`q τ` rows at each place `τ : Φ`. -/
def leadingWedgePi (q : Φ → ℕ)
    (T₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ))) :
    ∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ) :=
  fun τ ↦ leadingWedge (q τ) (T₀ τ)

@[simp]
theorem leadingWedgePi_apply (q : Φ → ℕ)
    (T₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ))) (τ : Φ) :
    leadingWedgePi q T₀ τ = leadingWedge (q τ) (T₀ τ) :=
  (rfl)

/-- The Kronecker product of one-place `leadingWedgeMatrix` matrices is the indicator matrix of
`leadingWedgePi q`. -/
theorem kroneckerPi_leadingWedgeMatrix_apply [Fintype Φ] {R : Type*} [CommMonoidWithZero R]
    [DecidableEq (∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))]
    [∀ τ, DecidableEq (ColumnStrictFilling (q τ + M τ) (μ τ))]
    (S : ∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))
    (T₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ))) :
    kroneckerPi (fun τ ↦ leadingWedgeMatrix R (q τ) (M τ) (μ τ)) S T₀ =
      if S = leadingWedgePi q T₀ then 1 else 0 := by
  simp [kroneckerPi_apply, Finset.prod_boole, funext_iff]

/-- **Multi-place evaluation compatibility:** for a finite family of places `τ : Φ` with
independent row cutoffs `q τ` and matrices `y τ`, `kroneckerPi` of `leadingWedgeMatrix` intertwines
the product tensor-embedding evaluation vectors of `y` and
`fun τ ↦ Matrix.fromBlocksOne (q τ) (y τ)` over every commutative ring `R`. -/
theorem kroneckerPi_leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector [Fintype Φ]
    [DecidableEq Φ] {R : Type*} [CommRing R]
    [∀ τ, DecidableEq (ColumnStrictFilling (q τ + M τ) (μ τ))]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ q τ + n τ)
    (y : ∀ τ, Matrix (Fin (M τ)) (Fin (n τ)) R) :
    kroneckerPi (fun τ ↦ leadingWedgeMatrix R (q τ) (M τ) (μ τ)) *ᵥ
        (kroneckerPi (fun τ ↦ tensorEmbedding R (M τ) ((μ τ).dropRows (q τ))) *ᵥ
          fun U₀ ↦ ∏ τ, evalVector ((μ τ).dropRows (q τ))
            (YoungDiagram.colLen_dropRows_le (hμ τ)) (y τ) (U₀ τ)) =
      kroneckerPi (fun τ ↦ tensorEmbedding R (q τ + M τ) (μ τ)) *ᵥ
        fun U ↦ ∏ τ, evalVector (μ τ) (hμ τ) (fromBlocksOne (q τ) (y τ)) (U τ) := by
  rw [kroneckerPi_mulVec_prod, kroneckerPi_mulVec_prod, kroneckerPi_mulVec_prod]
  funext S
  exact Finset.prod_congr rfl fun τ _ ↦
    congrFun (leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector (hμ τ) (y τ)) (S τ)

/-- **Multi-place tensor-image preservation:** for a finite family of places `τ : Φ` with
independent row cutoffs `q τ`, `kroneckerPi` of `leadingWedgeMatrix` maps the image of the product
tensor embedding of `fun τ ↦ (μ τ).dropRows (q τ)` into that of `μ` over every commutative ring
`R`. -/
theorem exists_kroneckerPi_tensorEmbedding_mulVec_eq [Fintype Φ] [DecidableEq Φ]
    {R : Type*} [CommRing R]
    [∀ τ, DecidableEq (ColumnStrictFilling (q τ + M τ) (μ τ))]
    (ζ : (∀ τ, BoundedSSYT (M τ) ((μ τ).dropRows (q τ))) → R) :
    ∃ η : (∀ τ, BoundedSSYT (q τ + M τ) (μ τ)) → R,
      kroneckerPi (fun τ ↦ tensorEmbedding R (q τ + M τ) (μ τ)) *ᵥ η =
        kroneckerPi (fun τ ↦ leadingWedgeMatrix R (q τ) (M τ) (μ τ)) *ᵥ
          (kroneckerPi (fun τ ↦ tensorEmbedding R (M τ) ((μ τ).dropRows (q τ))) *ᵥ ζ) := by
  refine ⟨kroneckerPi (fun τ ↦
      (leadingWedgeMatrix R (q τ) (M τ) (μ τ) *
        tensorEmbedding R (M τ) ((μ τ).dropRows (q τ))).submatrix ofBoundedSSYT id) *ᵥ ζ, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← kroneckerPi_mul, ← kroneckerPi_mul]
  congr 2
  funext τ
  exact tensorEmbedding_mul_submatrix_leadingWedgeMatrix

end MultiPlace

end TauCeti.DualWeylModule
