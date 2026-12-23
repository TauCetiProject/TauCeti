/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Row-padded matrices and leading-minor determinants

Given a square matrix `A : Matrix n n R` and a decidable predicate `p : n → Prop`, the
**row-padded matrix** `Matrix.rowPad p A` keeps the rows of `A` at indices `i` satisfying `p i`
and replaces all other rows by the corresponding rows of the identity matrix `1`.

Reindexing along `Equiv.sumCompl p : {i // p i} ⊕ {i // ¬ p i} ≃ n` puts `rowPad p A` in block
upper-triangular form `fromBlocks (A.toBlock p p) (A.toBlock p (fun i ↦ ¬ p i)) 0 1`, so
its determinant equals the principal minor `(A.toBlock p p).det` (`Matrix.det_rowPad`).
When `n = Fin m` and `p i := i.val < j` (`j ≤ m`), this recovers the leading minor of order `j`
(`Matrix.det_rowPad_lt`).

Whenever this principal minor is a unit, `rowPad p A` is invertible (`Matrix.isUnit_rowPad_iff`),
yielding a characterization of the columns of `(rowPad p A)⁻¹` at indices `b` with `¬ p b`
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
* `Matrix.det_rowPad`, `Matrix.det_rowPad_lt`, `Matrix.isUnit_rowPad_iff`:
  determinant equals the principal minor on `{i // p i}` (and the leading minor of order `j` for
  `i.val < j`).
* `Matrix.col_inv_rowPad_eq_of_mulVec_eq_zero`: inverse-column characterization when the principal
  minor is a unit.
* `Matrix.updateRow_rowPad_last`, `Matrix.det_updateRow_rowPad_last`: putting the last row of
  `A : Matrix (Fin (m + 1)) (Fin (m + 1)) R` back into `rowPad (· < j) A` gives the principal minor
  on the rows `a < j` and the last row.
* `Matrix.mul_submatrix_adjugate_rowPad_mul_submatrix_eq_det_smul`: for rows
  `P = A.submatrix e id` and the matching columns `α` of `adj (rowPad p A)`,
  `X α P = det (rowPad p A) • X` when `X adj (rowPad p A)` vanishes off the columns of `P` kept
  by `p`.
* `Matrix.mulVec_col_adjugate_rowPad_eq_zero`: if `p` keeps the rows `P` and `Xᴴ P` is
  skew-Hermitian, `X` kills the columns of `adj (rowPad p A)` off the range of `e`.

## Provenance

Adapted from `New.Filling.paddedLeading`, `New.Filling.det_paddedLeading`, and
`New.Filling.HasCellRank.exists_shared_frame_vector` in
`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean`, and
`New.Filling.HasCellRank.eq_zero_of_frameProducts_mulVec_eq_zero` in
`src/New/Spanning/RemainingTerms/Denominators.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
`Matrix.updateRow_rowPad_last` and `Matrix.det_updateRow_rowPad_last` are adapted from the step
`h_rows` of `New.Filling.HasCellRank.abs_norm_subframeMinor` in
`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`.
`Matrix.mul_submatrix_adjugate_rowPad_mul_submatrix_eq_det_smul` and
`Matrix.mulVec_col_adjugate_rowPad_eq_zero` generalise
`New.Filling.mul_paddedLeading_eq_submatrix_mul_isotropicRows`,
`New.Filling.mul_adjugate_mul_isotropicRows` and `New.Filling.mulVec_adjugate_top_eq_zero` in
`src/New/Spanning/RemainingTerms/FrameCount.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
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
block upper-triangular matrix with top-left block `A.toBlock p p` and bottom-right block
`1`. -/
theorem submatrix_rowPad_sumCompl (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    (rowPad p A).submatrix (Equiv.sumCompl p) (Equiv.sumCompl p) =
      fromBlocks (A.toBlock p p) (A.toBlock p (fun i ↦ ¬ p i)) 0 1 := by
  ext (i | i) (j | j)
  · simp [i.property]
  · simp [i.property, toBlock]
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
corresponding row of `1` leaves the principal minor `(A.toBlock p p).det`. -/
@[simp]
theorem det_rowPad (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    (rowPad p A).det = (A.toBlock p p).det := by
  rw [← det_submatrix_equiv_self (Equiv.sumCompl p), submatrix_rowPad_sumCompl,
    det_fromBlocks_zero₂₁, det_one, mul_one]

/-- Specialization of `det_rowPad` to the first `j` rows of a `Fin m × Fin m` matrix: its
determinant is the leading principal minor of order `j`. -/
theorem det_rowPad_lt {m j : ℕ} (hj : j ≤ m) (A : Matrix (Fin m) (Fin m) R) :
    (rowPad (fun i : Fin m ↦ i.val < j) A).det =
      (A.submatrix (Fin.castLE hj) (Fin.castLE hj)).det :=
  (det_rowPad _ A).trans (det_submatrix_castLE_eq_det_toSquareBlockProp A hj).symm

/-- `rowPad p A` is invertible if and only if the principal minor `(A.toBlock p p).det`
is a unit. -/
theorem isUnit_rowPad_iff (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    IsUnit (rowPad p A) ↔ IsUnit (A.toBlock p p).det := by
  rw [isUnit_iff_isUnit_det, det_rowPad]

/-- If the principal minor `(A.toBlock p p).det` is a unit and `¬ p b`, then a vector `v`
with `(A *ᵥ v) i = 0` for `p i` and `v i = (1 : Matrix n n R).col b i` for `¬ p i` equals column
`b` of `(rowPad p A)⁻¹`. -/
theorem col_inv_rowPad_eq_of_mulVec_eq_zero {p : n → Prop} [DecidablePred p] {A : Matrix n n R}
    (hdet : IsUnit (A.toBlock p p).det) {b : n} (hb : ¬ p b) {v : n → R}
    (hpos : ∀ i, p i → (A *ᵥ v) i = 0) (hneg : ∀ i, ¬ p i → v i = (1 : Matrix n n R).col b i) :
    (rowPad p A)⁻¹.col b = v := by
  have hmul : rowPad p A *ᵥ v = Pi.single b 1 := by
    refine (rowPad_mulVec_eq_iff A v (Pi.single b 1)).mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hib : i ≠ b := fun h ↦ hb (h ▸ hi)
      rw [hpos i hi, Pi.single_eq_of_ne hib]
    · rw [hneg i hi, col_apply, Matrix.one_apply, Pi.single_apply]
  calc (rowPad p A)⁻¹.col b = (rowPad p A)⁻¹ *ᵥ Pi.single b 1 := (mulVec_single_one _ b).symm
    _ = ((rowPad p A)⁻¹ * rowPad p A) *ᵥ v := by rw [← hmul, mulVec_mulVec]
    _ = v := by rw [nonsing_inv_mul _ (by rwa [det_rowPad]), one_mulVec]

/-- Putting the last row of `A` back into `rowPad (· < j) A` keeps the rows `a < j` and the last
row of `A`. -/
theorem updateRow_rowPad_last {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : ℕ) :
    (rowPad (fun a : Fin (m + 1) ↦ a.val < j) A).updateRow (Fin.last m) (A (Fin.last m)) =
      rowPad (fun a : Fin (m + 1) ↦ a.val < j ∨ a = Fin.last m) A := by
  ext a b
  by_cases ha : a = Fin.last m
  · subst ha
    simp
  · simp [rowPad_apply, ha]

/-- The determinant of `rowPad (· < j) A` with the last row of `A` put back is the principal minor
of `A` on the rows and columns `a < j` and the last one. -/
theorem det_updateRow_rowPad_last {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : ℕ) :
    ((rowPad (fun a : Fin (m + 1) ↦ a.val < j) A).updateRow (Fin.last m) (A (Fin.last m))).det =
      (A.toBlock (fun a ↦ a.val < j ∨ a = Fin.last m)
        (fun a ↦ a.val < j ∨ a = Fin.last m)).det := by
  rw [updateRow_rowPad_last, det_rowPad]

end Determinant

/-! ### Rows of a row-padded matrix -/

section RowPadSolve

variable {R l m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n]
  {p : n → Prop} [DecidablePred p]

/-- Let `Y = rowPad p A` and let `e` list some rows of `A`. If the columns `k` of `X adj Y` vanish
unless `p k` holds and `k` is in the range of `e`, then `X α P = det Y • X` for the rows
`P = A.submatrix e id` and the columns `α = (adj Y).submatrix id e`: only rows of `Y` that are
rows of `P` meet the nonzero columns of `X adj Y`. -/
theorem mul_submatrix_adjugate_rowPad_mul_submatrix_eq_det_smul (A : Matrix n n R)
    {e : m → n} (he : Function.Injective e) {X : Matrix l n R}
    (h : ∀ i k, (¬ p k ∨ k ∉ Set.range e) → (X * (rowPad p A).adjugate) i k = 0) :
    X * (rowPad p A).adjugate.submatrix id e * A.submatrix e id = (rowPad p A).det • X := by
  have hY : X * (rowPad p A).adjugate * rowPad p A = (rowPad p A).det • X := by
    rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  rw [← hY]
  ext i b
  have hl : (X * (rowPad p A).adjugate.submatrix id e * A.submatrix e id) i b =
      ∑ a, (X * (rowPad p A).adjugate) i (e a) * A (e a) b := by
    simp only [Matrix.mul_apply, submatrix_apply, id_eq]
  rw [hl, Matrix.mul_apply]
  refine Fintype.sum_of_injective e he _ _ (fun k hk ↦ by rw [h i k (.inr hk), zero_mul])
    fun a ↦ ?_
  by_cases ha : p (e a)
  · rw [rowPad_apply_of_pos A ha]
  · rw [h i (e a) (.inl ha), zero_mul, zero_mul]

/-- Let `Y = rowPad p A`, with `det Y ≠ 0`, and let `P = A.submatrix e id` list rows of `A` that
`p` keeps. If `Xᴴ P` is skew-hermitian, then `X` kills every column of `adj Y` whose index is not
in the range of `e`. -/
theorem mulVec_col_adjugate_rowPad_eq_zero [StarRing R] [NoZeroDivisors R]
    (A : Matrix n n R) {e : m → n} (he : Function.Injective e) (hp : ∀ a, p (e a))
    (hdet : (rowPad p A).det ≠ 0) {X : Matrix m n R}
    (h_gram : Xᴴ * A.submatrix e id = -((A.submatrix e id)ᴴ * X)) {k : n}
    (hk : k ∉ Set.range e) : X *ᵥ (rowPad p A).adjugate.col k = 0 := by
  classical
  have hP_adj (a : m) (b : n) : (A.submatrix e id * (rowPad p A).adjugate) a b =
      if e a = b then (rowPad p A).det else 0 := by
    have : (A.submatrix e id * (rowPad p A).adjugate) a b =
        (rowPad p A * (rowPad p A).adjugate) (e a) b := by
      simp only [Matrix.mul_apply, submatrix_apply, id_eq, rowPad_apply_of_pos A (hp a)]
    rw [this, mul_adjugate]
    simp [Matrix.one_apply]
  have h_col (M : Matrix m n R) : M *ᵥ (rowPad p A).adjugate.col k =
      fun a ↦ (M * (rowPad p A).adjugate) a k := by
    ext a
    rw [← col_mul_eq_mulVec_col, col_apply]
  have h_last : A.submatrix e id *ᵥ (rowPad p A).adjugate.col k = 0 := by
    rw [h_col]
    ext a
    rw [hP_adj, ite_eq_right_iff.2 fun h ↦ absurd ⟨a, h⟩ hk, Pi.zero_apply]
  have hPα : A.submatrix e id * (rowPad p A).adjugate.submatrix id e = (rowPad p A).det • 1 := by
    ext a b
    have : (A.submatrix e id * (rowPad p A).adjugate.submatrix id e) a b =
        (A.submatrix e id * (rowPad p A).adjugate) a (e b) := by
      simp only [Matrix.mul_apply, submatrix_apply, id_eq]
    simp only [this, hP_adj, he.eq_iff, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  have h_kill : ((A.submatrix e id)ᴴ * X) *ᵥ (rowPad p A).adjugate.col k = 0 := by
    rw [← neg_eq_zero, ← neg_mulVec, ← h_gram, ← mulVec_mulVec, h_last, mulVec_zero]
  have h_smul : star (rowPad p A).det • (X *ᵥ (rowPad p A).adjugate.col k) = 0 :=
    calc _ = ((A.submatrix e id * (rowPad p A).adjugate.submatrix id e)ᴴ * X) *ᵥ
          (rowPad p A).adjugate.col k := by
          rw [hPα, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
            smul_mulVec]
      _ = ((rowPad p A).adjugate.submatrix id e)ᴴ *ᵥ
          (((A.submatrix e id)ᴴ * X) *ᵥ (rowPad p A).adjugate.col k) := by
          rw [conjTranspose_mul, mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [h_kill, mulVec_zero]
  exact (smul_eq_zero_iff_right (star_ne_zero.2 hdet)).1 h_smul

end RowPadSolve

end Matrix
