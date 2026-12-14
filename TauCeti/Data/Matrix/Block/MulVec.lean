/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Block matrices acting on vectors supported on one block

Let `G` be a square matrix whose columns, reordered by a bijection `e : q ⊕ n₀ ≃ n`, are
`(A, B) · diag(X, 1)`. Then `G` sends the vector with coordinates `0` on `q` and `w` on `n₀`, read
along `e`, to `B w` (`Matrix.mulVec_sumElim_zero_comp_symm`).

## References

Ported from `src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

namespace Matrix

variable {R n n₀ q : Type*} [Semiring R] [Fintype n] [Fintype n₀] [DecidableEq n₀] [Fintype q]

/-- A matrix `G` whose columns, reordered by `e : q ⊕ n₀ ≃ n`, are `(A, B) · diag(X, 1)` sends the
vector with coordinates `0` on `q` and `w` on `n₀`, read along `e`, to `B w`. -/
theorem mulVec_sumElim_zero_comp_symm {A : Matrix n q R} {B : Matrix n n₀ R} {X : Matrix q q R}
    {G : Matrix n n R} {e : q ⊕ n₀ ≃ n}
    (h : fromCols A B * fromBlocks X 0 0 1 = G.submatrix id e) (w : n₀ → R) :
    G *ᵥ (Sum.elim 0 w ∘ e.symm) = B *ᵥ w := by
  have h' := congrArg (· *ᵥ Sum.elim (0 : q → R) w) h
  simp only [submatrix_mulVec_equiv, Function.comp_id, ← mulVec_mulVec, fromBlocks_mulVec,
    fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, Matrix.zero_mulVec,
    Matrix.one_mulVec, add_zero, zero_add] at h'
  exact h'.symm

end Matrix
