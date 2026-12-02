/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Row-padded matrices and leading-minor determinants

Given a square matrix `A : Matrix n n R` and a decidable predicate `p : n → Prop`, the
**row-padded matrix** `Matrix.rowPad p A` keeps the rows of `A` at indices `i` satisfying `p i`
and replaces all other rows by the corresponding rows of the identity matrix `1`.

Reindexing along `Equiv.sumCompl p : {i // p i} ⊕ {i // ¬ p i} ≃ n` puts `rowPad p A` in block
upper-triangular form `fromBlocks (A.submatrix Subtype.val Subtype.val) _ 0 1`, so its determinant
equals the principal minor `(A.submatrix ((↑) : {i // p i} → n) ((↑) : {i // p i} → n)).det`
(`Matrix.det_rowPad`). When `n = Fin m` and `p i := i.val < j` (`j ≤ m`), this recovers the
leading minor of order `j` (`Matrix.det_rowPad_lt`).

Whenever this principal minor is a unit, `rowPad p A` is invertible, yielding both a vanishing
criterion (`Matrix.eq_zero_of_mulVec_eq_zero_of_isUnit_det_submatrix`) and a characterization of
the columns of `(rowPad p A)⁻¹` at indices `b` with `¬ p b`
(`Matrix.col_inv_rowPad_eq_of_mulVec_eq_zero`).

## Main definitions

* `Matrix.rowPad`: replaces every row `i` with `¬ p i` in `A : Matrix n n R` by row `i` of `1`.

## Main results

* `Matrix.rowPad_def`, `Matrix.rowPad_apply`, `Matrix.rowPad_apply_of_pos`,
  `Matrix.rowPad_apply_of_neg`: entry formulas.
* `Matrix.rowPad_one`, `Matrix.rowPad_true`, `Matrix.rowPad_false`, `Matrix.map_rowPad`,
  `Matrix.submatrix_rowPad_sumCompl`: basic algebraic, functorial, and block identities.
* `Matrix.rowPad_mulVec_of_pos`, `Matrix.rowPad_mulVec_of_neg`, `Matrix.rowPad_mulVec_eq_iff`:
  action of `rowPad p A` on vectors.
* `Matrix.det_rowPad`, `Matrix.det_rowPad_lt`, `Matrix.isUnit_rowPad_iff`: determinant equals the
  principal minor on `{i // p i}` (and the leading minor of order `j` for `i.val < j`).
* `Matrix.eq_zero_of_mulVec_eq_zero_of_isUnit_det_submatrix`,
  `Matrix.col_inv_rowPad_eq_of_mulVec_eq_zero`: vanishing and inverse-column characterization when
  the principal minor is a unit.

## Provenance

Adapted from `New.Filling.paddedLeading`, `New.Filling.det_paddedLeading`, and
`New.Filling.HasCellRank.exists_shared_frame_vector` in
`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean`, and
`New.Filling.HasCellRank.eq_zero_of_frameProducts_mulVec_eq_zero` in
`src/New/Spanning/RemainingTerms/Denominators.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Matrix

/-! ### Definition and entrywise properties -/

section Basic

variable {R n : Type*} [Zero R] [One R] [DecidableEq n]

/-- The matrix obtained from `A : Matrix n n R` by keeping the rows `i` where `p i` holds and
replacing all other rows with rows of the identity matrix `1`. -/
def rowPad (p : n → Prop) [DecidablePred p] (A : Matrix n n R) : Matrix n n R :=
  of fun i j ↦ if p i then A i j else (1 : Matrix n n R) i j

/-- Unfolding lemma for `Matrix.rowPad`. -/
theorem rowPad_def (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    rowPad p A = of fun i j ↦ if p i then A i j else (1 : Matrix n n R) i j :=
  (rfl)

/-- General entry formula for `Matrix.rowPad`. -/
theorem rowPad_apply (p : n → Prop) [DecidablePred p] (A : Matrix n n R) (i j : n) :
    rowPad p A i j = if p i then A i j else (1 : Matrix n n R) i j :=
  (rfl)

/-- On a row `i` satisfying `p i`, `rowPad p A` agrees with `A`. -/
@[simp]
theorem rowPad_apply_of_pos {p : n → Prop} [DecidablePred p] (A : Matrix n n R) {i : n}
    (hi : p i) (j : n) : rowPad p A i j = A i j := by
  simp [rowPad, hi]

/-- On a row `i` not satisfying `p i`, `rowPad p A` agrees with the identity matrix `1`. -/
@[simp]
theorem rowPad_apply_of_neg {p : n → Prop} [DecidablePred p] (A : Matrix n n R) {i : n}
    (hi : ¬ p i) (j : n) : rowPad p A i j = (1 : Matrix n n R) i j := by
  simp [rowPad, hi]

/-- Row-padding the identity matrix gives the identity matrix. -/
@[simp]
theorem rowPad_one (p : n → Prop) [DecidablePred p] :
    rowPad p (1 : Matrix n n R) = 1 := by
  ext i j
  by_cases hi : p i <;> simp [hi]

/-- Row-padding with the everywhere-true predicate leaves `A` unchanged. -/
@[simp]
theorem rowPad_true (A : Matrix n n R) :
    rowPad (fun _ : n ↦ True) A = A := by
  ext i j
  simp

/-- Row-padding with the everywhere-false predicate produces the identity matrix `1`. -/
@[simp]
theorem rowPad_false (A : Matrix n n R) :
    rowPad (fun _ : n ↦ False) A = 1 := by
  ext i j
  simp

/-- Entrywise application of a `0`- and `1`-preserving map commutes with `Matrix.rowPad`. -/
@[simp]
theorem map_rowPad {S F : Type*} [Zero S] [One S] [FunLike F R S] [ZeroHomClass F R S]
    [OneHomClass F R S] (f : F) (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    (rowPad p A).map f = rowPad p (A.map f) := by
  ext i j
  by_cases hi : p i
  · simp [hi]
  · by_cases hij : i = j
    · subst hij
      simp [hi]
    · simp [hi, hij]

/-- Reindexing `rowPad p A` along `Equiv.sumCompl p : {i // p i} ⊕ {i // ¬ p i} ≃ n` yields a
block upper-triangular matrix with top-left block `A.submatrix Subtype.val Subtype.val` and
bottom-right block `1`. -/
theorem submatrix_rowPad_sumCompl (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    (rowPad p A).submatrix (Equiv.sumCompl p) (Equiv.sumCompl p) =
      fromBlocks (A.submatrix ((↑) : {i // p i} → n) ((↑) : {i // p i} → n))
        (A.submatrix ((↑) : {i // p i} → n) ((↑) : {i // ¬ p i} → n)) 0 1 := by
  ext (i | i) (j | j)
  · simp [i.property]
  · simp [i.property]
  · have hne : (i : n) ≠ (j : n) := fun h ↦ i.property (h ▸ j.property)
    simp [i.property, hne]
  · simp [i.property, Matrix.one_apply, Subtype.ext_iff]

end Basic

/-! ### Action on vectors -/

section MulVec

variable {R n : Type*} [NonAssocSemiring R] [Fintype n] [DecidableEq n]

/-- At an index `i` with `p i`, `(rowPad p A *ᵥ v) i` agrees with `(A *ᵥ v) i`. -/
@[simp]
theorem rowPad_mulVec_of_pos {p : n → Prop} [DecidablePred p] (A : Matrix n n R) (v : n → R)
    {i : n} (hi : p i) : (rowPad p A *ᵥ v) i = (A *ᵥ v) i := by
  simp [mulVec, dotProduct, hi]

/-- At an index `i` with `¬ p i`, `(rowPad p A *ᵥ v) i` equals `v i`. -/
@[simp]
theorem rowPad_mulVec_of_neg {p : n → Prop} [DecidablePred p] (A : Matrix n n R) (v : n → R)
    {i : n} (hi : ¬ p i) : (rowPad p A *ᵥ v) i = v i := by
  simp [mulVec, dotProduct, hi, Matrix.one_apply]

/-- `rowPad p A *ᵥ v = w` holds if and only if `(A *ᵥ v) i = w i` wherever `p i` holds and
`v i = w i` wherever `¬ p i` holds. -/
theorem rowPad_mulVec_eq_iff {p : n → Prop} [DecidablePred p] (A : Matrix n n R) (v w : n → R) :
    rowPad p A *ᵥ v = w ↔ (∀ i, p i → (A *ᵥ v) i = w i) ∧ (∀ i, ¬ p i → v i = w i) := by
  constructor
  · intro h
    exact ⟨fun i hi ↦ by rw [← rowPad_mulVec_of_pos A v hi, h],
      fun i hi ↦ by rw [← rowPad_mulVec_of_neg A v hi, h]⟩
  · rintro ⟨hpos, hneg⟩
    ext i
    by_cases hi : p i
    · rw [rowPad_mulVec_of_pos A v hi, hpos i hi]
    · rw [rowPad_mulVec_of_neg A v hi, hneg i hi]

end MulVec

/-! ### Determinant and invertibility -/

section Determinant

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **Determinant of a row-padded matrix**: replacing every row `i` with `¬ p i` by the
corresponding row of `1` leaves the principal minor on `{i // p i}` as the determinant. -/
@[simp]
theorem det_rowPad (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    (rowPad p A).det =
      (A.submatrix ((↑) : {i // p i} → n) ((↑) : {i // p i} → n)).det := by
  rw [← det_submatrix_equiv_self (Equiv.sumCompl p), submatrix_rowPad_sumCompl,
    det_fromBlocks_zero₂₁, det_one, mul_one]

/-- Specialization of `det_rowPad` to the first `j` rows of a `Fin m × Fin m` matrix: its
determinant is the leading principal minor of order `j`. -/
theorem det_rowPad_lt {m j : ℕ} (hj : j ≤ m) (A : Matrix (Fin m) (Fin m) R) :
    (rowPad (fun i : Fin m ↦ i.val < j) A).det =
      (A.submatrix (Fin.castLE hj) (Fin.castLE hj)).det := by
  rw [det_rowPad]
  let e : Fin j ≃ {i : Fin m // i.val < j} :=
    { toFun := fun i ↦ ⟨Fin.castLE hj i, i.isLt⟩
      invFun := fun i ↦ ⟨i.val.val, i.property⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun i ↦ by ext; rfl }
  exact (det_submatrix_equiv_self e _).symm

/-- `rowPad p A` is invertible if and only if the principal minor of `A` on `{i // p i}` is a
unit. -/
theorem isUnit_rowPad_iff (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    IsUnit (rowPad p A) ↔
      IsUnit (A.submatrix ((↑) : {i // p i} → n) ((↑) : {i // p i} → n)).det := by
  rw [isUnit_iff_isUnit_det, det_rowPad]

/-- If the principal minor of `A` on `{i // p i}` is a unit, then any vector `v` supported in
`{i // p i}` whose image `A *ᵥ v` vanishes on `{i // p i}` must be `0`. -/
theorem eq_zero_of_mulVec_eq_zero_of_isUnit_det_submatrix {p : n → Prop} [DecidablePred p]
    {A : Matrix n n R}
    (hdet : IsUnit (A.submatrix ((↑) : {i // p i} → n) ((↑) : {i // p i} → n)).det)
    {v : n → R} (hpos : ∀ i, p i → (A *ᵥ v) i = 0) (hneg : ∀ i, ¬ p i → v i = 0) :
    v = 0 := by
  have hmul : rowPad p A *ᵥ v = 0 := (rowPad_mulVec_eq_iff A v 0).mpr ⟨hpos, hneg⟩
  have hinv : (rowPad p A)⁻¹ * rowPad p A = 1 := nonsing_inv_mul _ (by rwa [det_rowPad])
  calc v = ((rowPad p A)⁻¹ * rowPad p A) *ᵥ v := by rw [hinv, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hmul, mulVec_zero]

/-- If the principal minor of `A` on `{i // p i}` is a unit and `¬ p b`, then a vector `v` with
`(A *ᵥ v) i = 0` for `p i` and `v i = (1 : Matrix n n R).col b i` for `¬ p i` equals column `b` of
`(rowPad p A)⁻¹`. -/
theorem col_inv_rowPad_eq_of_mulVec_eq_zero {p : n → Prop} [DecidablePred p] {A : Matrix n n R}
    (hdet : IsUnit (A.submatrix ((↑) : {i // p i} → n) ((↑) : {i // p i} → n)).det)
    {b : n} (hb : ¬ p b) {v : n → R} (hpos : ∀ i, p i → (A *ᵥ v) i = 0)
    (hneg : ∀ i, ¬ p i → v i = (1 : Matrix n n R).col b i) :
    (rowPad p A)⁻¹.col b = v := by
  have hmul : rowPad p A *ᵥ v = Pi.single b 1 := by
    refine (rowPad_mulVec_eq_iff A v (Pi.single b 1)).mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hib : i ≠ b := fun h ↦ hb (h ▸ hi)
      rw [hpos i hi, Pi.single_eq_of_ne hib]
    · rw [hneg i hi, col_apply, Matrix.one_apply, Pi.single_apply]
  have hinv : (rowPad p A)⁻¹ * rowPad p A = 1 := nonsing_inv_mul _ (by rwa [det_rowPad])
  calc (rowPad p A)⁻¹.col b = (rowPad p A)⁻¹ *ᵥ Pi.single b 1 := (mulVec_single_one _ b).symm
    _ = ((rowPad p A)⁻¹ * rowPad p A) *ᵥ v := by rw [← hmul, mulVec_mulVec]
    _ = v := by rw [hinv, one_mulVec]

end Determinant

end Matrix
