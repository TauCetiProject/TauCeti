/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.LeadingRows
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor
import TauCeti.LinearAlgebra.Matrix.Determinant.LeadingRows

/-!
# Leading-row specialization of Weyl tensors

Specializing a matrix of variables to `diag(1, Y)` kills every column-strict filling except
those whose first rows are filled with their row numbers. The surviving tensor coordinates
are the bideterminants on `Y` of the tableau with those rows deleted and the letters shifted.
This gives the evaluation identity and the induced map on Weyl coordinates used in
integral branching. Testing the map on the generic array avoids a characteristic-zero or
infinite-field assumption.

The statement follows `New.leadingWedgeMatrix_mulVec_weylEval` in
`grh/src/Lib/GLn/SchurModule/LeadingRows.lean` of <https://github.com/lsernau/grh-lean>,
revision `72fead102f663d5c7a407964a13dc0cf9d977207`, using the standard bideterminant basis
and an independent proof.
-/

public section

open Matrix MvPolynomial

namespace TauCeti

namespace DualWeylModule

open ColumnStrictFilling

variable {R : Type*} [CommRing R] {μ : YoungDiagram} {q N n : ℕ}

local notation "blockArray(" Y ")" =>
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin q) (Fin q) _) 0 0 Y)

private theorem det_submatrix_addLeadingRows_of_le (Y : Matrix (Fin N) (Fin n) R)
    (S : ColumnStrictFilling N (μ.dropRows q)) (j : Fin (μ.rowLen 0))
    (hh : μ.colLen j ≤ q + n) (hq : μ.colLen j ≤ q) :
    (blockArray(Y).submatrix (Set.powersetCard.ofFinEmbEquiv.symm (addLeadingRows S j))
      (Fin.castLE hh)).det = 1 := by
  have hr : (⇑(Set.powersetCard.ofFinEmbEquiv.symm (addLeadingRows S j))) =
      (Fin.castLE (show μ.colLen j ≤ q + N by omega)) := by
    funext i
    have hi := i.isLt.trans_le hq
    have hm : ((i : ℕ), (j : ℕ)) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr i.isLt
    rw [← filling_apply _ j i hm, filling_addLeadingRows_of_lt S hm hi]
    exact Fin.ext rfl
  rw [hr]
  exact det_submatrix_reindex_fromBlocks_one_of_le Y hq

private theorem det_submatrix_addLeadingRows (Y : Matrix (Fin N) (Fin n) R)
    (S : ColumnStrictFilling N (μ.dropRows q)) (j : Fin ((μ.dropRows q).rowLen 0))
    (j' : Fin (μ.rowLen 0)) (hjj : j'.val = j.val) (hh : μ.colLen j' ≤ q + n)
    (hh' : (μ.dropRows q).colLen j ≤ n) :
    (blockArray(Y).submatrix (Set.powersetCard.ofFinEmbEquiv.symm (addLeadingRows S j'))
      (Fin.castLE hh)).det =
    (Y.submatrix (Set.powersetCard.ofFinEmbEquiv.symm (S j)) (Fin.castLE hh')).det := by
  have hjmem : (0, (j : ℕ)) ∈ μ.dropRows q := YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt
  have hq : q ≤ μ.colLen j' := by
    have ht := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_dropRows.mp hjmem)
    rw [hjj]
    exact ht.le
  let e : Fin (q + (μ.dropRows q).colLen j) ≃ Fin (μ.colLen j') := finCongr (by
    rw [YoungDiagram.colLen_dropRows, ← hjj]
    exact Nat.add_sub_of_le hq)
  rw [← det_submatrix_equiv_self e, submatrix_submatrix]
  have he (i : Fin (q + (μ.dropRows q).colLen j)) : (e i : ℕ) = i := rfl
  have hr : (⇑(Set.powersetCard.ofFinEmbEquiv.symm (addLeadingRows S j')) ∘ ⇑e) =
      Fin.append (Fin.castAdd N) (Fin.natAdd q ∘ Set.powersetCard.ofFinEmbEquiv.symm (S j)) := by
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
    · have ha : (e (Fin.castAdd _ a) : ℕ) < q := a.isLt
      have hm := YoungDiagram.mem_iff_lt_colLen.mpr (e (Fin.castAdd _ a)).isLt
      simp only [Function.comp_apply, Fin.append_left, ← filling_apply _ j' _ hm,
        filling_addLeadingRows_of_lt S hm ha]
      exact Fin.ext rfl
    · have hm : ((a : ℕ), (j : ℕ)) ∈ μ.dropRows q := YoungDiagram.mem_iff_lt_colLen.mpr a.isLt
      have ea : (e (Fin.natAdd q a) : ℕ) = q + a := he _
      have hm'' := YoungDiagram.mem_iff_lt_colLen.mpr (e (Fin.natAdd q a)).isLt
      simp only [Function.comp_apply, Fin.append_right, ← filling_apply _ j' _ hm'',
        ← filling_apply S j a hm]
      exact (by simpa only [ea, hjj] using filling_addLeadingRows_add S hm)
  have hc : (Fin.castLE hh ∘ ⇑e) = Fin.castLE (Nat.add_le_add_left hh' q) :=
    funext fun _ ↦ Fin.ext rfl
  rw [hr, hc, det_submatrix_reindex_fromBlocks_one_append]

/-- On a block array with leading identity, an extended filling evaluates to the
bideterminant of its tail on the lower block. -/
theorem eval_bideterminant_addLeadingRows (Y : Matrix (Fin N) (Fin n) R)
    (hμ : μ.colLen 0 ≤ q + n) (S : ColumnStrictFilling N (μ.dropRows q)) :
    eval (fun p ↦ blockArray(Y) p.1 p.2) (bideterminant R μ hμ (addLeadingRows S).filling) =
      eval (fun p ↦ Y p.1 p.2)
        (bideterminant R (μ.dropRows q)
          (by rw [YoungDiagram.colLen_dropRows]; omega) S.filling) := by
  rw [eval_bideterminant_filling, eval_bideterminant_filling]
  have hlen : (μ.dropRows q).rowLen 0 ≤ μ.rowLen 0 := by
    simpa using μ.rowLen_anti 0 q (Nat.zero_le q)
  symm
  refine Fintype.prod_of_injective (Fin.castLE hlen) (Fin.castLE_injective hlen) _ _ ?_ ?_
  · intro j hj
    apply det_submatrix_addLeadingRows_of_le
    have hb : (μ.dropRows q).rowLen 0 ≤ j.val := by
      by_contra! h
      exact hj ⟨⟨j, h⟩, Fin.ext rfl⟩
    have hq : (μ.dropRows q).colLen j = 0 := by
      by_contra! h
      have hm : (0, (j : ℕ)) ∈ μ.dropRows q :=
        YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h)
      exact (Nat.not_lt_of_ge hb) (YoungDiagram.mem_iff_lt_rowLen.mp hm)
    rw [YoungDiagram.colLen_dropRows] at hq
    omega
  · intro j
    exact (det_submatrix_addLeadingRows Y S j (Fin.castLE hlen j) rfl _ _).symm

/-- If the filling is not an extension by leading rows, its bideterminant vanishes on an
array with leading identity. -/
theorem eval_bideterminant_eq_zero_of_not_mem_range_addLeadingRows
    (Y : Matrix (Fin N) (Fin n) R) (hμ : μ.colLen 0 ≤ q + n)
    {S : ColumnStrictFilling (q + N) μ}
    (hS : S ∉ Set.range (addLeadingRows : ColumnStrictFilling N (μ.dropRows q) → _)) :
    eval (fun p ↦ blockArray(Y) p.1 p.2) (bideterminant R μ hμ S.filling) = 0 := by
  rw [mem_range_addLeadingRows_iff] at hS
  push Not at hS
  obtain ⟨i, j, hij, hi, hne⟩ := hS
  let P (k : ℕ) := ∃ h : (k, j) ∈ μ, k < q ∧ (S.filling k j h : ℕ) ≠ k
  have hex : ∃ k, P k := ⟨i, hij, hi, hne⟩
  obtain ⟨hk, hq, hbad⟩ := Nat.find_spec hex
  let J : Fin (μ.rowLen 0) := ⟨j, YoungDiagram.mem_iff_lt_rowLen.mp
    (μ.up_left_mem (Nat.zero_le _) le_rfl hk)⟩
  let k : Fin (μ.colLen J) := ⟨Nat.find hex, YoungDiagram.mem_iff_lt_colLen.mp hk⟩
  rw [eval_bideterminant_filling]
  refine Finset.prod_eq_zero (Finset.mem_univ J) ?_
  apply det_submatrix_reindex_fromBlocks_one_eq_zero Y _ _ k hq
  intro a ha
  have hm : ((a : ℕ), j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr a.isLt
  have he : (S.filling a j hm : ℕ) = (k : ℕ) := by
    rw [ColumnStrictFilling.filling_apply S J a hm]
    exact ha
  have hb : (k : ℕ) < (S.filling k j hk : ℕ) :=
    lt_of_le_of_ne (S.le_filling_val hk) (Ne.symm hbad)
  rcases lt_or_ge (a : ℕ) (k : ℕ) with ha' | ha'
  · exact Nat.find_min hex ha' ⟨hm, ha'.trans hq, by omega⟩
  · have hmon : (S.filling k j hk : ℕ) ≤ (S.filling a j hm : ℕ) := by
      rw [ColumnStrictFilling.filling_apply S J k hk, ColumnStrictFilling.filling_apply S J a hm]
      exact (Set.powersetCard.ofFinEmbEquiv.symm (S J)).monotone ha'
    omega

open Classical in
/-- The coordinate embedding for leading rows: extend the smaller tensor by zero on the
fillings not obtained by prefixing the fixed leading rows. -/
noncomputable def leadingRowsMatrix (R : Type*) [CommRing R] (μ : YoungDiagram) (q N : ℕ) :
    Matrix (ColumnStrictFilling (q + N) μ) (ColumnStrictFilling N (μ.dropRows q)) R :=
  Matrix.of fun S T ↦ if addLeadingRows T = S then 1 else 0

open Classical in
/-- Each column is supported on the row obtained from its filling by adjoining the leading rows. -/
@[simp]
theorem leadingRowsMatrix_apply (S : ColumnStrictFilling (q + N) μ)
    (T : ColumnStrictFilling N (μ.dropRows q)) :
    leadingRowsMatrix R μ q N S T = if addLeadingRows T = S then 1 else 0 :=
  (rfl)

/-- The leading-row matrix is defined over the integers and commutes with base change. -/
@[simp]
theorem leadingRowsMatrix_map {A : Type*} [CommRing A] (f : R →+* A) :
    (leadingRowsMatrix R μ q N).map f = leadingRowsMatrix A μ q N := by
  classical
  ext S T
  by_cases h : addLeadingRows T = S <;> simp [h]

/-- An extended row reads off exactly the corresponding coordinate of the smaller tensor. -/
@[simp]
theorem leadingRowsMatrix_mulVec_addLeadingRows (v : ColumnStrictFilling N (μ.dropRows q) → R)
    (S : ColumnStrictFilling N (μ.dropRows q)) :
    (leadingRowsMatrix R μ q N *ᵥ v) (addLeadingRows S) = v S := by
  classical
  simp [leadingRowsMatrix, Matrix.mulVec, dotProduct, addLeadingRows_injective.eq_iff]

/-- All other rows of the leading-row embedding give zero. -/
theorem leadingRowsMatrix_mulVec_eq_zero_of_not_mem_range
    (v : ColumnStrictFilling N (μ.dropRows q) → R) {S : ColumnStrictFilling (q + N) μ}
    (hS : S ∉ Set.range (addLeadingRows : ColumnStrictFilling N (μ.dropRows q) → _)) :
    (leadingRowsMatrix R μ q N *ᵥ v) S = 0 := by
  classical
  have hh (T : ColumnStrictFilling N (μ.dropRows q)) : addLeadingRows T ≠ S :=
    fun ht ↦ hS ⟨T, ht⟩
  simp [leadingRowsMatrix, Matrix.mulVec, dotProduct, hh]

/-- The leading-row tensor map carries the tensor of evaluations at `Y` to the tensor of
evaluations at `diag(1, Y)`. It holds over any commutative ring, including over `ℤ`. -/
theorem leadingRowsMatrix_mulVec_tensorEmbedding_evalVector
    (Y : Matrix (Fin N) (Fin n) R) (hμ : μ.colLen 0 ≤ q + n) :
    leadingRowsMatrix R μ q N *ᵥ (tensorEmbedding R N (μ.dropRows q) *ᵥ
      evalVector (μ.dropRows q) (by rw [YoungDiagram.colLen_dropRows]; omega) Y) =
      tensorEmbedding R (q + N) μ *ᵥ evalVector μ hμ (blockArray(Y)) := by
  funext S
  by_cases hS : S ∈ Set.range (addLeadingRows : ColumnStrictFilling N (μ.dropRows q) → _)
  · obtain ⟨T, rfl⟩ := hS
    rw [leadingRowsMatrix_mulVec_addLeadingRows, tensorEmbedding_mulVec_evalVector_apply,
      tensorEmbedding_mulVec_evalVector_apply, eval_bideterminant_addLeadingRows]
  · rw [leadingRowsMatrix_mulVec_eq_zero_of_not_mem_range _ hS,
      tensorEmbedding_mulVec_evalVector_apply,
      eval_bideterminant_eq_zero_of_not_mem_range_addLeadingRows Y hμ hS]

/-- The leading-row tensor map preserves the Weyl lattice. The induced Weyl-module map is
obtained by keeping the entries indexed by semistandard tableaux of the larger shape. -/
theorem tensorEmbedding_mul_submatrix_leadingRowsMatrix :
    tensorEmbedding R (q + N) μ *
      (leadingRowsMatrix R μ q N * tensorEmbedding R N (μ.dropRows q)).submatrix
        ofBoundedSSYT id = leadingRowsMatrix R μ q N * tensorEmbedding R N (μ.dropRows q) := by
  classical
  let ν := μ.dropRows q
  let Y := mvPolynomialX (Fin N) (Fin (ν.colLen 0)) R
  let v := evalVector ν le_rfl Y
  let P := leadingRowsMatrix R μ q N * tensorEmbedding R N ν
  let A := tensorEmbedding R (q + N) μ
  let C₀ := C (σ := Fin N × Fin (ν.colLen 0)) (R := R)
  have hμ : μ.colLen 0 ≤ q + ν.colLen 0 := by
    dsimp only [ν]
    rw [YoungDiagram.colLen_dropRows]
    omega
  have hP : P.map C₀ *ᵥ v = A.map C₀ *ᵥ evalVector μ hμ (blockArray(Y)) := by
    simpa only [P, A, v, Matrix.map_mul, leadingRowsMatrix_map, tensorEmbedding_map,
      Matrix.mulVec_mulVec] using leadingRowsMatrix_mulVec_tensorEmbedding_evalVector Y hμ
  have hrows := congrArg (fun u ↦ u ∘ ColumnStrictFilling.ofBoundedSSYT) hP
  have hv : (P.submatrix ofBoundedSSYT id).map C₀ *ᵥ v = evalVector μ hμ (blockArray(Y)) := by
    have hl := submatrix_mulVec_equiv (P.map C₀) v ofBoundedSSYT (Equiv.refl _)
    have hr := submatrix_mulVec_equiv (A.map C₀) (evalVector μ hμ (blockArray(Y)))
      ofBoundedSSYT (Equiv.refl _)
    simp only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id] at hl hr
    rw [← submatrix_map, hl, hrows, ← hr]
    dsimp only [A]
    rw [tensorEmbedding_map, submatrix_tensorEmbedding_ofBoundedSSYT, one_mulVec]
  have hh : (A * P.submatrix ofBoundedSSYT id).map C₀ *ᵥ v = P.map C₀ *ᵥ v := by
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hv, hP]
  ext S T
  have hlin := linearIndependent_bideterminant_ssytFilling R N ν le_rfl
  refine congrFun (hlin.fintypeLinearCombination_injective ?_) T
  have hv' (U : BoundedSSYT N ν) : v U = bideterminant R ν le_rfl (ssytFilling U) := by
    dsimp only [v]
    rw [evalVector_apply, ← map_bideterminant R C₀, eval_map]
    simp [C₀, Y, mvPolynomialX_apply, eval₂_eta]
  simpa only [Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    hv', smul_eq_C_mul] using congrFun hh S

end DualWeylModule

end TauCeti
