/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi

/-!
# Left inverses of Kronecker products

## Main results

* `Matrix.exists_mul_kroneckerPi_submatrix_eq_one`: a finite Kronecker product of rectangular
  matrices over a commutative semiring has a left inverse if each factor does. The result allows
  the rows of the product to be reindexed by an equivalence of finite types.
-/

public section

namespace Matrix

/-- Let `A` be a finite family of rectangular matrices over a commutative semiring with finite
row types and decidable equality on the column types. If each `A s` has a left inverse, then
`kroneckerPi A` with its rows reindexed by a finite type `ι` through `e` has a left inverse. -/
theorem exists_mul_kroneckerPi_submatrix_eq_one {S R ι : Type*} [Fintype S] [CommSemiring R]
    [Fintype ι] {a b : S → Type*} [∀ s, Fintype (a s)]
    [∀ s, DecidableEq (b s)] {A : ∀ s, Matrix (a s) (b s) R} (e : ι ≃ (∀ s, a s))
    (h : ∀ s, ∃ L : Matrix (b s) (a s) R, L * A s = 1) :
    ∃ L : Matrix (∀ s, b s) ι R, L * (kroneckerPi A).submatrix e id = 1 := by
  classical
  choose L hL using h
  refine ⟨(kroneckerPi L).submatrix id e, ?_⟩
  rw [submatrix_mul_equiv, ← kroneckerPi_mul]
  simp only [hL, kroneckerPi_one, submatrix_id_id]

end Matrix
