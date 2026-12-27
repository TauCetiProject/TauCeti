/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd

import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Products of principal minors as polynomials in the matrix entries

For a weight `w` with natural number values the product of principal minors
`Matrix.principalMinorProd` of an invertible matrix is a product of principal minors without
denominators, hence the value at the matrix entries of a polynomial that depends only on `w`. If
the values of `w` are at most `N` and the matrix has size `n`, it is a product of `N` minors of size
at most `n`, so this polynomial has total degree at most `N * n`.

## Main results

* `Matrix.exists_totalDegree_le_forall_principalMinorProd_eq_eval`: the polynomial, with the bound
  on its degree.
-/

public section

open MvPolynomial

namespace Matrix

/-- Let `w` be a weight with values in `{0, …, N}` on a finite index type `ι`. There is a polynomial
in the entries of an `ι × ι` matrix, of total degree at most `N` times the number of indices, whose
value at every invertible matrix `g` is the product of principal minors of `g` of weight `w`. -/
theorem exists_totalDegree_le_forall_principalMinorProd_eq_eval {ι : Type*} [Fintype ι]
    [DecidableEq ι] (K : Type*) [Field K] {w : ι → ℕ} {N : ℕ} (hw : ∀ i, w i ≤ N) :
    ∃ p : MvPolynomial (ι × ι) K, p.totalDegree ≤ N * Fintype.card ι ∧
      ∀ g : Matrix ι ι K, g.det ≠ 0 →
        g.principalMinorProd (fun i ↦ (w i : ℤ)) = eval (fun q ↦ g q.1 q.2) p := by
  refine ⟨∏ j ∈ Finset.range N, (mvPolynomialX ι ι K).principalMinor {i | j < w i}, ?_, ?_⟩
  · -- Each factor is a determinant of size at most `card ι` with entries of degree one.
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card ι) fun j _ ↦ ?_).trans_eq (by simp)
    rw [principalMinor_def]
    refine (totalDegree_det_le (d := 1) fun a b ↦ ?_).trans ?_
    · simp
    · simpa using Fintype.card_subtype_le (· ∈ ({i | j < w i} : Finset ι))
  · intro g hg
    rw [principalMinorProd_natCast_eq_prod_range hg hw, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [principalMinor_def, principalMinor_def, RingHom.map_det, RingHom.mapMatrix_apply,
      ← submatrix_map, ← RingHom.mapMatrix_apply, mvPolynomialX_mapMatrix_eval]

end Matrix
