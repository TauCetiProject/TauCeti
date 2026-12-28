/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Two-line arrays and matrices of natural numbers

A **two-line array** over linear orders `α` and `β` is a list of pairs `(u₁, v₁), …, (uₙ, vₙ)`
which is weakly increasing in the lexicographic order; these are the inputs of the
Robinson--Schensted--Knuth correspondence (`TauCeti.robinsonSchenstedKnuthEquiv`). When `α` and `β`
are finite, a two-line array is the same thing as a matrix of natural numbers indexed by `α` and
`β`: the entry at `(i, j)` is the number of occurrences of the pair `(i, j)`
(`TauCeti.twoLineArrayEquivMatrix`). Under this correspondence the bottom letters of the array
are counted by the column sums of the matrix, and the array is unchanged, up to order, by
swapping its two lines exactly when the matrix is symmetric.

## Main definitions

* `TauCeti.twoLineArrayEquivMatrix`: two-line arrays over finite linear orders correspond to
  matrices of natural numbers.

## Main statements

* `TauCeti.count_map_snd_eq_sum_twoLineArrayEquivMatrix`: the number of occurrences of a bottom
  letter is the corresponding column sum.
* `TauCeti.perm_map_swap_iff_twoLineArrayEquivMatrix_eq_transpose`: swapping the two lines
  corresponds to transposing the matrix.
* `TauCeti.perm_map_swap_iff_isSymm_twoLineArrayEquivMatrix`: symmetric two-line arrays
  correspond to symmetric matrices.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Section 7.11.
-/

public section

namespace TauCeti

open List

variable {α β : Type*} [LinearOrder α] [LinearOrder β] [Fintype α] [Fintype β]

/-- **Two-line arrays are matrices of natural numbers**: a two-line array over `α` and `β`
corresponds to the matrix whose entry at `(i, j)` counts the occurrences of the pair `(i, j)`. -/
noncomputable def twoLineArrayEquivMatrix :
    {ws : List (α × β) // (ws.map toLex).SortedLE} ≃ Matrix α β ℕ :=
  Equiv.ofBijective (fun ws => Matrix.of fun i j => ws.val.count (i, j))
    ⟨fun ws vs h => by
        have hc (p : α × β) : ws.val.count p = vs.val.count p := by
          simpa only [Matrix.of_apply] using congrFun (congrFun h p.1) p.2
        -- Sorted lists with the same entries, counted with multiplicity, are equal.
        exact Subtype.ext <| map_injective_iff.mpr toLex.injective <|
          ((perm_iff_count.mpr hc).map toLex).eq_of_sortedLE ws.property vs.property,
      fun A => by
        -- Sort the multiset of pairs in which `(i, j)` occurs `A i j` times.
        let s : Multiset (α ×ₗ β) := (Finsupp.toMultiset
          (Finsupp.equivFunOnFinite.symm fun p : α × β => A p.1 p.2)).map toLex
        refine ⟨⟨(s.sort (· ≤ ·)).map ofLex, ?_⟩, Matrix.ext fun i j => ?_⟩
        · rw [map_map, Function.comp_def, map_congr_left fun x _ => toLex_ofLex x, map_id']
          exact (Multiset.pairwise_sort s (· ≤ ·)).sortedLE
        · simp [← Multiset.coe_count, ← Multiset.map_coe, s, Function.comp_def]⟩

/-- The entry of the matrix of a two-line array at `(i, j)` counts the occurrences of `(i, j)`. -/
@[simp]
theorem twoLineArrayEquivMatrix_apply (ws : {ws : List (α × β) // (ws.map toLex).SortedLE})
    (i : α) (j : β) : twoLineArrayEquivMatrix ws i j = ws.val.count (i, j) :=
  (rfl)

/-- The two-line array of a matrix `A` contains the pair `(i, j)` exactly `A i j` times. -/
@[simp]
theorem _root_.Matrix.count_twoLineArrayEquivMatrix_symm (A : Matrix α β ℕ) (i : α) (j : β) :
    (twoLineArrayEquivMatrix.symm A).val.count (i, j) = A i j := by
  rw [← twoLineArrayEquivMatrix_apply, Equiv.apply_symm_apply]

/-- The number of occurrences of `j` among the bottom letters of a two-line array is the `j`-th
column sum of its matrix. -/
theorem count_map_snd_eq_sum_twoLineArrayEquivMatrix
    (ws : {ws : List (α × β) // (ws.map toLex).SortedLE}) (j : β) :
    (ws.val.map Prod.snd).count j = ∑ i, twoLineArrayEquivMatrix ws i j := by
  simp only [twoLineArrayEquivMatrix_apply]
  induction ws.val with
  | nil => simp
  | cons p l ih =>
    simp only [map_cons, count_cons, ih, Finset.sum_add_distrib, beq_iff_eq, Prod.ext_iff]
    by_cases h : p.2 = j <;> simp [h]

/-- One two-line array is obtained from another, up to order, by swapping the two lines exactly when
its matrix is the transpose of the matrix of the other. -/
theorem perm_map_swap_iff_twoLineArrayEquivMatrix_eq_transpose
    (vs : {vs : List (β × α) // (vs.map toLex).SortedLE})
    (ws : {ws : List (α × β) // (ws.map toLex).SortedLE}) :
    vs.val.Perm (ws.val.map Prod.swap) ↔
      twoLineArrayEquivMatrix vs = (twoLineArrayEquivMatrix ws).transpose := by
  rw [perm_iff_count, ← Matrix.ext_iff, Prod.forall]
  refine forall₂_congr fun j i => ?_
  rw [← Prod.swap_prod_mk, count_map_of_injective _ _ Prod.swap_injective, Prod.swap_prod_mk]
  simp

/-- A two-line array is unchanged, up to order, by swapping its two lines exactly when its matrix
is symmetric. -/
theorem perm_map_swap_iff_isSymm_twoLineArrayEquivMatrix
    (ws : {ws : List (α × α) // (ws.map toLex).SortedLE}) :
    ws.val.Perm (ws.val.map Prod.swap) ↔ (twoLineArrayEquivMatrix ws).IsSymm :=
  (perm_map_swap_iff_twoLineArrayEquivMatrix_eq_transpose ws ws).trans eq_comm

end TauCeti
