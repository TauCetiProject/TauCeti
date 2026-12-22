/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Matrix

/-!
# Elementary facts about Coxeter matrices

This file defines the Coxeter matrix `TauCeti.coxeterMatrixAInfty` of type `A_∞` on `ℕ`, whose
Coxeter group is the group of finitary permutations of `ℕ` and whose Hecke algebra is the infinite
type-A Hecke algebra, and gives convenient equations for its entries. Mathlib's type-`A` Coxeter
matrix on `Fin m` is its restriction to the first `m` indices
(`TauCeti.coxeterMatrixA_eq_coxeterMatrixAInfty`), from which the corresponding equations for the
entries of `CoxeterMatrix.A m` follow. For type B, `CoxeterMatrix.B_natAdd` describes terminal
restrictions. In types B and F₄ any two edges labelled four coincide
(`CoxeterMatrix.B_apply_eq_four_unique` and `CoxeterMatrix.F₄_apply_eq_four_unique`).
Every vertex in F₄ is incident with an edge labelled three, whereas the last vertex of
a nonempty B diagram has no such edge.
For the dihedral matrices, `CoxeterMatrix.I_apply_of_ne`
gives the off-diagonal entry and `CoxeterMatrix.G₂_eq_I` identifies G₂ with `CoxeterMatrix.I 4`.

The file also defines the restriction `CoxeterMatrix.restrict` of a Coxeter matrix to a set
of indices and records functoriality of `CoxeterMatrix.reindex`
(`CoxeterMatrix.reindex_refl`, `CoxeterMatrix.reindex_reindex`).
-/

public section

namespace TauCeti

/-- The Coxeter matrix of type `A_∞` on `ℕ`: neighbouring indices carry the entry `3` and indices
at distance at least two carry the entry `2`. Its Coxeter group is the group of finitary
permutations of `ℕ`, with simple reflections the adjacent transpositions. -/
def coxeterMatrixAInfty : CoxeterMatrix ℕ where
  M := Matrix.of fun i j : ℕ ↦ if i = j then 1 else if j + 1 = i ∨ i + 1 = j then 3 else 2
  isSymm := Matrix.IsSymm.ext fun i j ↦ by grind [Matrix.of_apply]
  diagonal := by simp
  off_diagonal i j h := by grind [Matrix.of_apply]

/-- The entries of the Coxeter matrix of type `A_∞`, unfolded. -/
theorem coxeterMatrixAInfty_apply (i j : ℕ) :
    coxeterMatrixAInfty i j = if i = j then 1 else if j + 1 = i ∨ i + 1 = j then 3 else 2 :=
  (rfl)

/-- Neighbouring indices of the Coxeter matrix of type `A_∞` carry the entry `3`. -/
theorem coxeterMatrixAInfty_eq_three {i j : ℕ} (h : i + 1 = j ∨ j + 1 = i) :
    coxeterMatrixAInfty i j = 3 := by
  rw [coxeterMatrixAInfty_apply]
  split_ifs <;> omega

/-- Indices of the Coxeter matrix of type `A_∞` at distance at least two carry the entry `2`. -/
theorem coxeterMatrixAInfty_eq_two {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    coxeterMatrixAInfty i j = 2 := by
  rw [coxeterMatrixAInfty_apply]
  split_ifs <;> omega

variable {m : ℕ} {i j : Fin m}

/-- The entries of Mathlib's type-`A` Coxeter matrix, unfolded. -/
theorem coxeterMatrixA_apply (i j : Fin m) :
    CoxeterMatrix.A m i j =
      if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 :=
  rfl

/-- The type-`A` Coxeter matrix on `Fin m` is the restriction of the Coxeter matrix of type `A_∞`
to the first `m` indices. -/
theorem coxeterMatrixA_eq_coxeterMatrixAInfty (i j : Fin m) :
    CoxeterMatrix.A m i j = coxeterMatrixAInfty i j := by
  simp only [coxeterMatrixA_apply, coxeterMatrixAInfty_apply, Fin.ext_iff]

/-- Neighbouring indices of the type-`A` Coxeter matrix carry the entry `3`. -/
theorem coxeterMatrixA_eq_three (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    CoxeterMatrix.A m i j = 3 := by
  rw [coxeterMatrixA_eq_coxeterMatrixAInfty, coxeterMatrixAInfty_eq_three h]

/-- Indices of the type-`A` Coxeter matrix at distance at least two carry the entry `2`. -/
theorem coxeterMatrixA_eq_two (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    CoxeterMatrix.A m i j = 2 := by
  rw [coxeterMatrixA_eq_coxeterMatrixAInfty, coxeterMatrixAInfty_eq_two h]

end TauCeti

namespace CoxeterMatrix

/-- Restricting the type B matrix to its last `n` indices gives the type B matrix of rank `n`. -/
@[simp] theorem B_natAdd {n : ℕ} (k : ℕ) (i j : Fin n) :
    CoxeterMatrix.B (k + n) (Fin.natAdd k i) (Fin.natAdd k j) = CoxeterMatrix.B n i j := by
  simp only [CoxeterMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_natAdd]
  split_ifs <;> omega

/-- The last vertex of a nonempty type B diagram meets no edge labelled three. -/
@[simp] theorem B_last_ne_three {n : ℕ} (j : Fin (n + 1)) :
    CoxeterMatrix.B (n + 1) (Fin.last n) j ≠ 3 := by
  simp only [CoxeterMatrix.B, Matrix.of_apply, Fin.val_last, Fin.ext_iff]
  split_ifs <;> omega

/-- Any two entries equal to four in a type B matrix have the same unordered pair of indices. -/
theorem B_apply_eq_four_unique {n : ℕ} {i j a b : Fin n}
    (h : CoxeterMatrix.B n i j = 4) (h' : CoxeterMatrix.B n a b = 4) :
    i = a ∧ j = b ∨ i = b ∧ j = a := by
  simp only [CoxeterMatrix.B, Matrix.of_apply, Fin.ext_iff] at *
  split_ifs at h h' <;> omega

/-- Every vertex of F₄ meets an edge labelled three. -/
theorem exists_F₄_eq_three (i : Fin 4) : ∃ j, F₄ i j = 3 := by
  fin_cases i <;> decide

/-- Any two entries equal to four in F₄ have the same unordered pair of indices. -/
theorem F₄_apply_eq_four_unique {i j a b : Fin 4} (h : F₄ i j = 4) (h' : F₄ a b = 4) :
    i = a ∧ j = b ∨ i = b ∧ j = a := by
  have h4 (x y : Fin 4) : F₄ x y = 4 → x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1 := by
    fin_cases x <;> fin_cases y <;> decide
  grind

/-- Mathlib indexes the dihedral matrices by the edge label minus two. -/
@[simp] theorem I_apply_of_ne (m : ℕ) {i j : Fin 2} (hij : i ≠ j) :
    CoxeterMatrix.I m i j = m + 2 := by
  simp [CoxeterMatrix.I, hij]

/-- The Coxeter matrix of G₂ is the dihedral matrix with edge label six. -/
theorem G₂_eq_I : G₂ = CoxeterMatrix.I 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

variable {B B' B'' : Type*} (M : CoxeterMatrix B)

/-- Reindexing a Coxeter matrix by the identity equivalence leaves it unchanged. -/
@[simp]
theorem reindex_refl : M.reindex (Equiv.refl B) = M := by
  ext
  rfl

/-- Reindexing a Coxeter matrix twice is reindexing by the composite equivalence. -/
@[simp]
theorem reindex_reindex (e : B ≃ B') (e' : B' ≃ B'') :
    (M.reindex e).reindex e' = M.reindex (e.trans e') := by
  ext
  rfl

/-- The **restriction** of a Coxeter matrix to a set `J` of indices: the Coxeter matrix on `J` with
the same entries. Along the inclusion `Subtype.val`, `CoxeterSystem.parabolicHom` identifies its
Coxeter group with the standard parabolic subgroup of `J`. -/
def restrict (J : Set B) : CoxeterMatrix J where
  M := M.M.submatrix (↑) (↑)
  isSymm := M.isSymm.submatrix _
  diagonal i := M.diagonal i
  off_diagonal i i' h := M.off_diagonal i i' (Subtype.coe_injective.ne h)

/-- The entries of the restriction are the entries of the original matrix. -/
@[simp]
theorem restrict_apply (J : Set B) (i i' : J) : M.restrict J i i' = M i i' :=
  -- `(rfl)`, not `rfl`: the body of `restrict` is not `@[expose]`d, so this must not be inferred
  -- `@[defeq]`.
  (rfl)

end CoxeterMatrix
