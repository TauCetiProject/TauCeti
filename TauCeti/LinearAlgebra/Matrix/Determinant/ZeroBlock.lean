/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants of matrices with a large zero block

If a square matrix of size `n` vanishes on the rows `I` and the columns `J` with
`#I + #J > n`, then its determinant is zero: every permutation sends some column of `J` to a row
of `I`, so every term of the Leibniz expansion contains a zero entry. This is the easy half of the
Frobenius–König theorem.

## Main results

* `Matrix.det_eq_zero_of_card_lt_card_add_card`: a zero block on `I × J` with
  `#I + #J > n` forces the determinant to vanish.
-/

public section

open Finset

namespace Matrix

/-- **Zero blocks.** A square matrix that vanishes on the rows `I` and the columns `J`, where
`#I + #J` exceeds the size of the matrix, has determinant zero. -/
theorem det_eq_zero_of_card_lt_card_add_card {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} {I J : Finset n} (hIJ : Fintype.card n < #I + #J)
    (h : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) : A.det = 0 := by
  by_contra hA
  obtain ⟨σ, hσ⟩ := exists_perm_forall_ne_zero_of_det_ne_zero hA
  obtain ⟨i, hi⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ I)
    (subset_univ (J.map σ.toEmbedding)) (by simpa using hIJ)
  obtain ⟨hiI, hiJ⟩ := mem_inter.1 hi
  obtain ⟨j, hj, rfl⟩ := mem_map.1 hiJ
  exact hσ j (h _ hiI j hj)

end Matrix
