/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic

/-!
# Iterated mutation of concrete matrices stored as lists of rows

To certify by `decide` that some matrix in the mutation class of a concrete square integer matrix
has a large entry product, it is convenient to store the matrix as a list of rows and to
materialize a new list of rows after every mutation step. Each cell of the new list is computed by
the explicit mutation formula, which agrees with `TauCeti.matrixMutation`, so the list computation
agrees with matrix mutation word by word.

## Main definitions

* `TauCeti.listEntry`: the entry `(i, j)` of a list of rows, with missing entries read as `0`.
* `TauCeti.listMatrix`: the `n × n` matrix with entries read from a list of rows.
* `TauCeti.listMatrixMutation`, `TauCeti.listMatrixMutationWord`: one-step and iterated mutation
  of an `n × n` matrix stored as a list of rows.

## Main results

* `TauCeti.matrixMutationWord_listMatrix`: mutating `listMatrix n M` along a word `w` gives the
  matrix read from `listMatrixMutationWord n M w`.
-/

public section

namespace TauCeti

/-- The entry `(i, j)` of a matrix stored as a list of rows; missing entries are read as `0`. -/
@[expose] def listEntry (M : List (List ℤ)) (i j : ℕ) : ℤ :=
  (M.getD i []).getD j 0

/-- The `n × n` integer matrix whose entries are read from a list of rows. -/
@[expose] def listMatrix (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ listEntry M i j

/-- Mutation in direction `k` of the `n × n` matrix stored as the list of rows `M`, returned as a
list of rows. Each cell is given by the explicit mutation formula, with `x⁺ = max x 0` and
`x⁻ = max (-x) 0`, so that `decide` evaluates long mutation words without unfolding the order
instances behind `TauCeti.matrixMutation`; `TauCeti.listMatrix_listMatrixMutation` identifies the
two. -/
@[expose] def listMatrixMutation (n : ℕ) (M : List (List ℤ)) (k : Fin n) : List (List ℤ) :=
  List.ofFn fun i : Fin n ↦ List.ofFn fun j : Fin n ↦
    if i = k ∨ j = k then -listEntry M i j
    else listEntry M i j + max (listEntry M i k) 0 * max (listEntry M k j) 0 -
      max (-listEntry M i k) 0 * max (-listEntry M k j) 0

/-- Iterated mutation, in reading order, of the `n × n` matrix stored as the list of rows `M`. -/
@[expose]
def listMatrixMutationWord (n : ℕ) (M : List (List ℤ)) (w : List (Fin n)) : List (List ℤ) :=
  w.foldl (listMatrixMutation n) M

/-- Reading back a list-of-rows mutation gives the matrix mutation. -/
theorem listMatrix_listMatrixMutation (n : ℕ) (M : List (List ℤ)) (k : Fin n) :
    listMatrix n (listMatrixMutation n M k) =
      matrixMutation (Function.Embedding.refl (Fin n)) (listMatrix n M) k := by
  ext i j
  simp [listMatrix, listEntry, listMatrixMutation, List.getD_eq_getElem?_getD, matrixMutation_apply,
    posPart_def, negPart_def]

/-- Mutating `listMatrix n M` along a word gives the matrix read from the list-of-rows mutation
along the same word. -/
theorem matrixMutationWord_listMatrix (n : ℕ) (M : List (List ℤ)) (w : List (Fin n)) :
    matrixMutationWord (Function.Embedding.refl (Fin n)) (listMatrix n M) w =
      listMatrix n (listMatrixMutationWord n M w) := by
  induction w generalizing M with
  | nil => simp [listMatrixMutationWord]
  | cons k w ih =>
    rw [matrixMutationWord_cons, ← listMatrix_listMatrixMutation, ih]
    simp only [listMatrixMutationWord, List.foldl_cons]

end TauCeti
