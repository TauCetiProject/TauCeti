/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Entries of Cartan matrices

Entry characterizations of the standard Cartan matrices across arbitrary rank, together with
basic structural lemmas for `Matrix.IsSimplyLaced`:

* `CartanMatrix.A_apply_eq_neg_one_iff`: entries equal to `-1` in the type-`A` Cartan matrix are
  exactly consecutive pairs of indices.
* `CartanMatrix.B_apply_eq_neg_two_iff`, `CartanMatrix.B_apply_neg_iff`,
  `CartanMatrix.B_apply_eq_zero_iff_symm`, `CartanMatrix.B_apply_eq_neg_one_of_le_neg_two`, and
  `CartanMatrix.B_apply_mem_of_ne`: entry characterizations of the type-`B` Cartan matrix.
* `CartanMatrix.isSimplyLaced_B_iff` and `CartanMatrix.isSimplyLaced_C_iff`: the type-`B` and
  type-`C` Cartan matrices are simply laced exactly in rank at most `1`.
* `CartanMatrix.D_apply_eq_neg_one_iff`: entries equal to `-1` in the type-`D` Cartan matrix
  connect the branch node `2` to the two fork leaves `0` and `1`, and connect consecutive stem
  indices from `2` on (vacuously none when `n ≤ 2`).
* `CartanMatrix.E_ne_of_eq_neg_one`: an entry equal to `-1` in the generalized type-`E` Cartan
  matrix has distinct row and column indices, supplying the distinctness hypothesis for
  adjacent-root Serre relations.
* `CartanMatrix.toNat_neg_G₂`: the exponents of the higher Serre relations of type `G₂` are `0`,
  `3`, `1` and `0`.
* `Matrix.IsSimplyLaced.submatrix` and `Matrix.isSimplyLaced_submatrix_equiv`: invariance of
  `Matrix.IsSimplyLaced` under injective principal submatrices and simultaneous relabellings.
* `Matrix.IsSimplyLaced.isSymm_of_eq_zero_imp`: a simply-laced matrix with symmetric vanishing
  pattern is symmetric.
-/

public section

namespace CartanMatrix

/-- Entries equal to `-1` in the type-`A` Cartan matrix are exactly consecutive pairs of
indices. -/
lemma A_apply_eq_neg_one_iff {n : ℕ} (i j : Fin n) :
    A n i j = -1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  simp only [A, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> simp_all

/-- The unique double entry in the type-B Cartan matrix is the oriented last edge. -/
lemma B_apply_eq_neg_two_iff {n : ℕ} (i j : Fin n) :
    B n i j = -2 ↔ i.val + 2 = n ∧ j.val + 1 = n := by
  simp only [B, Matrix.of_apply]
  split_ifs <;> simp_all <;> omega

/-- Negative entries in the type-B Cartan matrix are exactly consecutive pairs of indices. -/
lemma B_apply_neg_iff {n : ℕ} (i j : Fin n) :
    B n i j < 0 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  simp only [B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- The zero pattern of the type-`B` Cartan matrix is symmetric. -/
lemma B_apply_eq_zero_iff_symm {n : ℕ} (i j : Fin n) : B n i j = 0 ↔ B n j i = 0 := by
  simp only [B, Matrix.of_apply]
  split_ifs <;> norm_num at * <;> omega

/-- In the type-`B` Cartan matrix, the entry opposite a `-2` (or smaller) entry is `-1`. -/
lemma B_apply_eq_neg_one_of_le_neg_two {n : ℕ} {i j : Fin n} (h : B n j i ≤ -2) :
    B n i j = -1 := by
  simp only [B, Matrix.of_apply] at h ⊢
  split_ifs at * <;> omega

/-- Every off-diagonal entry of the type-`B` Cartan matrix is `0`, `-1` or `-2`. -/
lemma B_apply_mem_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    B n i j ∈ ({0, -1, -2} : Set ℤ) := by
  simp only [B, Matrix.of_apply]
  split_ifs <;> simp_all

/-- The type-`B` Cartan matrix is simply laced if and only if its rank is at most `1`, in which
case it has no off-diagonal entries. -/
@[simp]
lemma isSimplyLaced_B_iff {n : ℕ} : (B n).IsSimplyLaced ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    have hij : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      simp only [ne_eq, Fin.mk.injEq]; omega
    have h2 : B n ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = -2 :=
      (B_apply_eq_neg_two_iff _ _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
    rcases h hij with h1 | h1 <;> omega
  · intro hn
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
    exact Subsingleton.pairwise

/-- The type-`C` Cartan matrix is simply laced if and only if its rank is at most `1`, in which
case it has no off-diagonal entries. -/
@[simp]
lemma isSimplyLaced_C_iff {n : ℕ} : (C n).IsSimplyLaced ↔ n ≤ 1 := by
  rw [← B_transpose, Matrix.isSimplyLaced_transpose, isSimplyLaced_B_iff]

/-- Entries equal to `-1` in the type-`D` Cartan matrix connect the branch index `2` to the two
fork leaves `0` and `1`, and connect consecutive stem indices from `2` on, in every rank `n` (with
no `-1` entries when `n ≤ 2`). Mathlib puts the fork first. -/
lemma D_apply_eq_neg_one_iff {n : ℕ} (i j : Fin n) :
    D n i j = -1 ↔
      (i.val = 2 ∧ j.val < 2) ∨
      (j.val = 2 ∧ i.val < 2) ∨
      (i.val + 1 = j.val ∧ 2 ≤ i.val) ∨
      (j.val + 1 = i.val ∧ 2 ≤ j.val) := by
  simp only [D, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> simp_all
  have := i.isLt
  have := j.isLt
  omega

/-- Nodes joined by an entry `-1` in the type-`E` Cartan matrix are distinct, in every rank. -/
theorem E_ne_of_eq_neg_one {n : ℕ} {i j : Fin n} (hij : E n i j = -1) : i ≠ j := by
  rintro rfl
  exact (by decide : (2 : ℤ) ≠ -1) ((E_diag n i).symm.trans hij)

/-- The exponents `-CMᵢⱼ` of the higher Serre relations of type `G₂` are `0`, `3`, `1` and `0`. -/
theorem toNat_neg_G₂ : (-G₂ 0 0).toNat = 0 ∧ (-G₂ 0 1).toNat = 3 ∧
    (-G₂ 1 0).toNat = 1 ∧ (-G₂ 1 1).toNat = 0 := by
  decide

end CartanMatrix

namespace Matrix

variable {α : Type*} {A : Matrix α α ℤ}

/-- A principal submatrix of a simply-laced matrix along an injective index map is simply
laced. -/
protected theorem IsSimplyLaced.submatrix (h : A.IsSimplyLaced) {β : Type*} {f : β → α}
    (hf : Function.Injective f) : (A.submatrix f f).IsSimplyLaced :=
  fun _ _ hij ↦ h (hf.ne hij)

/-- Simultaneous relabelling of rows and columns preserves and reflects simple-lacedness. -/
@[simp]
lemma isSimplyLaced_submatrix_equiv {β : Type*} (e : β ≃ α) :
    (A.submatrix e e).IsSimplyLaced ↔ A.IsSimplyLaced :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩

/-- A simply-laced matrix whose zero pattern is symmetric is symmetric: each off-diagonal entry is
`0` or `-1`, so vanishing on one side forces vanishing on the other and hence equality. -/
theorem IsSimplyLaced.isSymm_of_eq_zero_imp (h : A.IsSimplyLaced)
    (hzero : ∀ i j, A i j = 0 → A j i = 0) : A.IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rcases eq_or_ne j i with rfl | hji
  · rfl
  · have h1 := hzero j i
    have h2 := hzero i j
    rcases h hji with _ | _ <;> rcases h hji.symm with _ | _ <;> omega

end Matrix
