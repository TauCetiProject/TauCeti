/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Block
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor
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
* `TauCeti.DualWeylModule.leadingWedgePi` and `TauCeti.DualWeylModule.leadingWedgeMatrixPi`:
  the corresponding lift and indicator matrix for a finite family of places `τ : Φ` with
  independent row cutoffs `q τ`.

## Main results

* `TauCeti.DualWeylModule.leadingWedgeMatrix_mulVec_leadingWedge` and
  `TauCeti.DualWeylModule.leadingWedgeMatrix_mulVec_of_notMem_range`: action of
  `leadingWedgeMatrix` on vectors.
* `TauCeti.DualWeylModule.eval_bideterminant_fromBlocksOne_leadingWedge` and
  `TauCeti.DualWeylModule.eval_bideterminant_fromBlocksOne_eq_zero`: evaluation of column-strict
  bideterminants at `Matrix.fromBlocksOne q y`.
* `TauCeti.DualWeylModule.leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector` and
  `TauCeti.DualWeylModule.leadingWedgeMatrixPi_mulVec_tensorEmbedding_evalVector`: evaluation
  compatibility for one place and for a finite family of places with independent cutoffs `q τ`,
  over every commutative ring `R`.
* `TauCeti.DualWeylModule.exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrix` and
  `TauCeti.DualWeylModule.exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrixPi`: tensor-image
  preservation for one place and for a finite family of places with independent cutoffs `q τ`,
  over every commutative ring `R`.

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

/-- For a column `j` of height `μ.colLen j ≤ q`, evaluating the `j`-th column minor of
`leadingWedge q T₀` at `Matrix.fromBlocksOne q y` gives `1`. -/
private theorem eval_columnMinor_fromBlocksOne_leadingWedge_of_colLen_le (hμ : μ.colLen 0 ≤ q + n)
    (y : Matrix (Fin M) (Fin n) R) (T₀ : ColumnStrictFilling M (μ.dropRows q))
    {j : ℕ} (hjq : μ.colLen j ≤ q) :
    eval (fun p ↦ fromBlocksOne q y p.fst p.snd)
        (columnMinor R μ hμ (leadingWedge q T₀).filling j) = 1 := by
  rw [eval_columnMinor]
  have hsub : (fromBlocksOne q y).submatrix
      (fun i : Fin (μ.colLen j) ↦ (leadingWedge q T₀).filling i j
        (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ)) = 1 := by
    ext a b
    have ha : (a : ℕ) < q := lt_of_lt_of_le a.isLt hjq
    have hb : (b : ℕ) < q := lt_of_lt_of_le b.isLt hjq
    have hcol :=
      Fin.castLE_eq_castAdd ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) ⟨b, hb⟩ b.isLt
    rw [submatrix_apply, filling_leadingWedge_of_lt _ _ ha, hcol, fromBlocksOne_apply_castAdd,
      Matrix.one_apply]
    simp [Fin.ext_iff]
  rw [hsub, det_one]

/-- For every column `j`, evaluating the `j`-th column minor of `leadingWedge q T₀` at
`Matrix.fromBlocksOne q y` equals the `j`-th column minor of `T₀` at `y`. -/
theorem eval_columnMinor_fromBlocksOne_leadingWedge (hμ : μ.colLen 0 ≤ q + n)
    (y : Matrix (Fin M) (Fin n) R) (T₀ : ColumnStrictFilling M (μ.dropRows q)) (j : ℕ) :
    eval (fun p ↦ fromBlocksOne q y p.fst p.snd)
        (columnMinor R μ hμ (leadingWedge q T₀).filling j) =
      eval (fun p ↦ y p.fst p.snd)
        (columnMinor R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ) T₀.filling j) := by
  by_cases hqj : q ≤ μ.colLen j
  · have hμq := YoungDiagram.colLen_dropRows_le hμ
    rw [eval_columnMinor, eval_columnMinor]
    let e : Fin (μ.colLen j) ≃ Fin q ⊕ Fin ((μ.dropRows q).colLen j) :=
      (finCongr (by rw [YoungDiagram.colLen_dropRows]; omega)).trans finSumFinEquiv.symm
    rw [← Matrix.det_reindex_self e]
    have hinl_lt (a : Fin q) : (e.symm (Sum.inl a)).val < q := by simp [e]
    have hinr_val (a : Fin ((μ.dropRows q).colLen j)) :
        (e.symm (Sum.inr a)).val = q + a.val := by simp [e]
    have hcol_inl (b : Fin q) :
        Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) (e.symm (Sum.inl b)) =
          Fin.castAdd n b := by
      have heq : e.symm (Sum.inl b) = ⟨b.val, lt_of_lt_of_le b.isLt hqj⟩ := Fin.ext (by simp [e])
      rw [heq, Fin.castLE_eq_castAdd]
    have hcol_inr (b : Fin ((μ.dropRows q).colLen j)) :
        Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) (e.symm (Sum.inr b)) =
          Fin.natAdd q (Fin.castLE
            (((μ.dropRows q).colLen_anti 0 j (Nat.zero_le j)).trans hμq) b) :=
      Fin.ext (by simp [e])
    have hblk : Matrix.reindex e e ((fromBlocksOne q y).submatrix
        (fun i : Fin (μ.colLen j) ↦ (leadingWedge q T₀).filling i j
          (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ))) =
        Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0
          (y.submatrix (fun i : Fin ((μ.dropRows q).colLen j) ↦
              T₀.filling i j (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))
            (Fin.castLE (((μ.dropRows q).colLen_anti 0 j (Nat.zero_le j)).trans hμq))) := by
      ext (a | a) (b | b)
      · have h1 : (⟨(e.symm (Sum.inl a)).val, hinl_lt a⟩ : Fin q) = a := Fin.ext (by simp [e])
        simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₁,
          filling_leadingWedge_of_lt _ _ (hinl_lt a), h1, hcol_inl b,
          fromBlocksOne_castAdd_castAdd]
      · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply,
          filling_leadingWedge_of_lt _ _ (hinl_lt a), hcol_inr b, fromBlocksOne_castAdd_natAdd]
      · have ha : ((a : ℕ), j) ∈ μ.dropRows q := YoungDiagram.mem_iff_lt_colLen.mpr a.isLt
        simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply,
          hinr_val a, filling_leadingWedge_add T₀ ha, hcol_inl b, fromBlocksOne_natAdd_castAdd]
      · have ha : ((a : ℕ), j) ∈ μ.dropRows q := YoungDiagram.mem_iff_lt_colLen.mpr a.isLt
        simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₂,
          hinr_val a, filling_leadingWedge_add T₀ ha, hcol_inr b, fromBlocksOne_natAdd_natAdd]
    rw [hblk, det_fromBlocks_zero₂₁, det_one, one_mul]
  · have h0 : (μ.dropRows q).colLen j = 0 := by rw [YoungDiagram.colLen_dropRows]; omega
    rw [eval_columnMinor_fromBlocksOne_leadingWedge_of_colLen_le hμ y T₀ (Nat.le_of_not_le hqj),
      eval_columnMinor]
    have : IsEmpty (Fin ((μ.dropRows q).colLen j)) := by rw [h0]; infer_instance
    rw [Matrix.det_isEmpty]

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

/-- **Tensor-image preservation:** over every commutative ring `R`, `leadingWedgeMatrix R q M μ`
maps the image of `tensorEmbedding R M (μ.dropRows q)` into the image of
`tensorEmbedding R (q + M) μ`. -/
theorem exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrix
    [DecidableEq (ColumnStrictFilling (q + M) μ)] (ζ : BoundedSSYT M (μ.dropRows q) → R) :
    ∃ η : BoundedSSYT (q + M) μ → R,
      tensorEmbedding R (q + M) μ *ᵥ η =
        leadingWedgeMatrix R q M μ *ᵥ (tensorEmbedding R M (μ.dropRows q) *ᵥ ζ) := by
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
  refine ⟨Φ.map (Int.castRingHom R) *ᵥ ζ, ?_⟩
  have hR := congrArg (Matrix.map · (Int.castRingHom R)) hZ
  simp only [Matrix.map_mul, tensorEmbedding_map, leadingWedgeMatrix_map] at hR
  rw [Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec]

end Evaluation

section MultiPlace

variable {Φ : Type*} {q M n : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- Lifting a family of column-strict fillings of `(μ τ).dropRows (q τ)` by inserting the first
`q τ` rows at each place `τ : Φ`. -/
def leadingWedgePi (q : Φ → ℕ)
    (T₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ))) :
    ∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ) :=
  fun τ ↦ leadingWedge (q τ) (T₀ τ)

/-- The indicator matrix on tuples of column-strict fillings sending each tuple `T₀` to
`leadingWedgePi q T₀`, factoring entrywise over `τ : Φ` as the product of `leadingWedgeMatrix`. -/
def leadingWedgeMatrixPi (R : Type*) [Zero R] [One R] (q M : Φ → ℕ) (μ : Φ → YoungDiagram)
    [DecidableEq (∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))] :
    Matrix (∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))
      (∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ))) R :=
  Matrix.of fun S T₀ ↦ if S = leadingWedgePi q T₀ then 1 else 0

@[simp]
theorem leadingWedgeMatrixPi_apply {R : Type*} [Zero R] [One R]
    [DecidableEq (∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))]
    (S : ∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))
    (T₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ))) :
    leadingWedgeMatrixPi R q M μ S T₀ = if S = leadingWedgePi q T₀ then 1 else 0 :=
  (rfl)

/-- Entrywise factorization of `leadingWedgeMatrixPi` as a product of one-place
`leadingWedgeMatrix` factors over `τ : Φ`. -/
theorem leadingWedgeMatrixPi_eq_prod [Fintype Φ] {R : Type*} [CommSemiring R]
    [DecidableEq (∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))]
    [∀ τ, DecidableEq (ColumnStrictFilling (q τ + M τ) (μ τ))]
    (S : ∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))
    (T₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ))) :
    leadingWedgeMatrixPi R q M μ S T₀ =
      ∏ τ, leadingWedgeMatrix R (q τ) (M τ) (μ τ) (S τ) (T₀ τ) := by
  by_cases h : S = leadingWedgePi q T₀
  · subst h
    simp [leadingWedgeMatrixPi_apply, leadingWedgePi]
  · simp only [leadingWedgeMatrixPi_apply, h, ↓reduceIte]
    have hex : ∃ τ, S τ ≠ leadingWedge (q τ) (T₀ τ) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨τ, hτ⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [leadingWedgeMatrix_apply, hτ])).symm

private theorem mul_prod_apply [Fintype Φ] {R : Type*} [CommSemiring R] [DecidableEq Φ]
    {α β γ : Φ → Type*} [∀ τ, Fintype (β τ)]
    (A : ∀ τ, Matrix (α τ) (β τ) R) (B : ∀ τ, Matrix (β τ) (γ τ) R)
    (i : ∀ τ, α τ) (k : ∀ τ, γ τ) :
    ((Matrix.of fun (i : ∀ τ, α τ) (j : ∀ τ, β τ) ↦ ∏ τ, A τ (i τ) (j τ)) *
      (Matrix.of fun (j : ∀ τ, β τ) (k : ∀ τ, γ τ) ↦ ∏ τ, B τ (j τ) (k τ))) i k =
      ∏ τ, (A τ * B τ) (i τ) (k τ) := by
  calc
    ((Matrix.of fun (i : ∀ τ, α τ) (j : ∀ τ, β τ) ↦ ∏ τ, A τ (i τ) (j τ)) *
      (Matrix.of fun (j : ∀ τ, β τ) (k : ∀ τ, γ τ) ↦ ∏ τ, B τ (j τ) (k τ))) i k
      = ∑ j : ∀ τ, β τ, (∏ τ, A τ (i τ) (j τ)) * (∏ τ, B τ (j τ) (k τ)) := rfl
    _ = ∑ j : ∀ τ, β τ, ∏ τ, A τ (i τ) (j τ) * B τ (j τ) (k τ) := by
        simp_rw [Finset.prod_mul_distrib]
    _ = ∏ τ, (A τ * B τ) (i τ) (k τ) :=
        (Fintype.prod_sum fun τ b ↦ A τ (i τ) b * B τ b (k τ)).symm

private theorem mulVec_prod_apply [Fintype Φ] {R : Type*} [CommSemiring R] [DecidableEq Φ]
    {α β : Φ → Type*} [∀ τ, Fintype (β τ)]
    (A : ∀ τ, Matrix (α τ) (β τ) R) (v : ∀ τ, β τ → R) (i : ∀ τ, α τ) :
    ((Matrix.of fun (i : ∀ τ, α τ) (j : ∀ τ, β τ) ↦ ∏ τ, A τ (i τ) (j τ)) *ᵥ
        (fun j ↦ ∏ τ, v τ (j τ))) i =
      ∏ τ, (A τ *ᵥ v τ) (i τ) := by
  calc
    ((Matrix.of fun (i : ∀ τ, α τ) (j : ∀ τ, β τ) ↦ ∏ τ, A τ (i τ) (j τ)) *ᵥ
        (fun j ↦ ∏ τ, v τ (j τ))) i
      = ∑ j : ∀ τ, β τ, (∏ τ, A τ (i τ) (j τ)) * (∏ τ, v τ (j τ)) := rfl
    _ = ∑ j : ∀ τ, β τ, ∏ τ, A τ (i τ) (j τ) * v τ (j τ) := by
        simp_rw [Finset.prod_mul_distrib]
    _ = ∏ τ, (A τ *ᵥ v τ) (i τ) :=
        (Fintype.prod_sum fun τ b ↦ A τ (i τ) b * v τ b).symm

/-- **Multi-place evaluation compatibility of `leadingWedgeMatrixPi`:** for a finite family of
places `τ : Φ` with independent row cutoffs `q τ` and matrices `y τ`, `leadingWedgeMatrixPi`
intertwines the product tensor-embedding evaluation vectors of `y` and
`fun τ ↦ Matrix.fromBlocksOne (q τ) (y τ)` over every commutative ring `R`. -/
theorem leadingWedgeMatrixPi_mulVec_tensorEmbedding_evalVector [Fintype Φ] {R : Type*} [CommRing R]
    [DecidableEq Φ] [DecidableEq (∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ q τ + n τ)
    (y : ∀ τ, Matrix (Fin (M τ)) (Fin (n τ)) R) :
    leadingWedgeMatrixPi R q M μ *ᵥ
        ((Matrix.of fun (S₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ)))
            (U₀ : ∀ τ, BoundedSSYT (M τ) ((μ τ).dropRows (q τ))) ↦
            ∏ τ, tensorEmbedding R (M τ) ((μ τ).dropRows (q τ)) (S₀ τ) (U₀ τ)) *ᵥ
          (fun U₀ ↦ ∏ τ, evalVector ((μ τ).dropRows (q τ))
            (YoungDiagram.colLen_dropRows_le (hμ τ)) (y τ) (U₀ τ))) =
      (Matrix.of fun (S : ∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))
          (U : ∀ τ, BoundedSSYT (q τ + M τ) (μ τ)) ↦
          ∏ τ, tensorEmbedding R (q τ + M τ) (μ τ) (S τ) (U τ)) *ᵥ
        (fun U ↦ ∏ τ, evalVector (μ τ) (hμ τ) (fromBlocksOne (q τ) (y τ)) (U τ)) := by
  classical
  have hΛ : leadingWedgeMatrixPi R q M μ =
      Matrix.of fun S T₀ ↦ ∏ τ, leadingWedgeMatrix R (q τ) (M τ) (μ τ) (S τ) (T₀ τ) := by
    ext S T₀; exact leadingWedgeMatrixPi_eq_prod S T₀
  ext S
  rw [hΛ, mulVec_prod_apply]
  have hL : (Matrix.of fun (S₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ)))
        (U₀ : ∀ τ, BoundedSSYT (M τ) ((μ τ).dropRows (q τ))) ↦
        ∏ τ, tensorEmbedding R (M τ) ((μ τ).dropRows (q τ)) (S₀ τ) (U₀ τ)) *ᵥ
      (fun U₀ ↦ ∏ τ, evalVector ((μ τ).dropRows (q τ))
        (YoungDiagram.colLen_dropRows_le (hμ τ)) (y τ) (U₀ τ)) =
      fun S₀ ↦ ∏ τ, (tensorEmbedding R (M τ) ((μ τ).dropRows (q τ)) *ᵥ
        evalVector ((μ τ).dropRows (q τ)) (YoungDiagram.colLen_dropRows_le (hμ τ)) (y τ)) (S₀ τ) :=
    funext fun S₀ ↦ mulVec_prod_apply _ _ S₀
  rw [hL, mulVec_prod_apply]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  exact congrFun (leadingWedgeMatrix_mulVec_tensorEmbedding_evalVector (hμ τ) (y τ)) (S τ)

/-- **Multi-place tensor-image preservation:** for a finite family of places `τ : Φ` with
independent row cutoffs `q τ`, `leadingWedgeMatrixPi` maps the image of the product tensor
embedding of `fun τ ↦ (μ τ).dropRows (q τ)` into that of `μ` over every commutative ring `R`. -/
theorem exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrixPi [Fintype Φ] {R : Type*} [CommRing R]
    [DecidableEq Φ] [DecidableEq (∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))]
    (ζ : (∀ τ, BoundedSSYT (M τ) ((μ τ).dropRows (q τ))) → R) :
    ∃ η : (∀ τ, BoundedSSYT (q τ + M τ) (μ τ)) → R,
      (Matrix.of fun (S : ∀ τ, ColumnStrictFilling (q τ + M τ) (μ τ))
          (U : ∀ τ, BoundedSSYT (q τ + M τ) (μ τ)) ↦
          ∏ τ, tensorEmbedding R (q τ + M τ) (μ τ) (S τ) (U τ)) *ᵥ η =
        leadingWedgeMatrixPi R q M μ *ᵥ
          ((Matrix.of fun (S₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ)))
              (U₀ : ∀ τ, BoundedSSYT (M τ) ((μ τ).dropRows (q τ))) ↦
              ∏ τ, tensorEmbedding R (M τ) ((μ τ).dropRows (q τ)) (S₀ τ) (U₀ τ)) *ᵥ ζ) := by
  classical
  let A : ∀ τ, Matrix (BoundedSSYT (q τ + M τ) (μ τ))
      (BoundedSSYT (M τ) ((μ τ).dropRows (q τ))) R := fun τ U U₀ ↦
    (exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrix (R := R) (q := q τ) (M := M τ) (μ := μ τ)
      (Pi.single U₀ 1)).choose U
  have hA (τ : Φ) :
      tensorEmbedding R (q τ + M τ) (μ τ) * A τ =
        leadingWedgeMatrix R (q τ) (M τ) (μ τ) *
          tensorEmbedding R (M τ) ((μ τ).dropRows (q τ)) := by
    ext S U₀
    have hL : (tensorEmbedding R (q τ + M τ) (μ τ) * A τ) S U₀ =
        (tensorEmbedding R (q τ + M τ) (μ τ) *ᵥ fun U ↦ A τ U U₀) S := rfl
    have hR : (leadingWedgeMatrix R (q τ) (M τ) (μ τ) *
          tensorEmbedding R (M τ) ((μ τ).dropRows (q τ))) S U₀ =
        (leadingWedgeMatrix R (q τ) (M τ) (μ τ) *ᵥ
          (tensorEmbedding R (M τ) ((μ τ).dropRows (q τ)) *ᵥ Pi.single U₀ 1)) S := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hL, hR]
    exact congrFun
      (exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrix (R := R) (q := q τ) (M := M τ)
        (μ := μ τ) (Pi.single U₀ 1)).choose_spec S
  refine ⟨(Matrix.of fun (U : ∀ τ, BoundedSSYT (q τ + M τ) (μ τ))
      (U₀ : ∀ τ, BoundedSSYT (M τ) ((μ τ).dropRows (q τ))) ↦ ∏ τ, A τ (U τ) (U₀ τ)) *ᵥ ζ, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  have hΛ : leadingWedgeMatrixPi R q M μ =
      Matrix.of fun S T₀ ↦ ∏ τ, leadingWedgeMatrix R (q τ) (M τ) (μ τ) (S τ) (T₀ τ) := by
    ext S T₀; exact leadingWedgeMatrixPi_eq_prod S T₀
  ext S U₀
  rw [hΛ, mul_prod_apply, mul_prod_apply]
  exact Finset.prod_congr rfl fun τ _ ↦ congrFun (congrFun (hA τ) (S τ)) (U₀ τ)

end MultiPlace

end TauCeti.DualWeylModule
