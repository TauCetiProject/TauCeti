/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.End.Idempotent
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Conjugacy of idempotent matrices of equal rank

Two idempotent square matrices over a field with the same rank are conjugate by an invertible
matrix (`Matrix.exists_semiconjBy_of_isIdempotentElem`). This is the matrix form of
`Module.End.exists_linearEquiv_semiconjBy_of_isIdempotentElem`, transported along the action of
matrices on column vectors.
-/

public section

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Two idempotent matrices of the same rank are conjugate: `g * q = p * g` for some invertible
`g`. -/
theorem exists_semiconjBy_of_isIdempotentElem {p q : Matrix n n K} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h : q.rank = p.rank) :
    ∃ g : GL n K, SemiconjBy (g : Matrix n n K) q p := by
  have hidem {e : Matrix n n K} (he : IsIdempotentElem e) : IsIdempotentElem e.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, he.eq]
  obtain ⟨e, he⟩ := Module.End.exists_linearEquiv_semiconjBy_of_isIdempotentElem (hidem hp)
    (hidem hq) (by rw [finrank_range_mulVecLin, finrank_range_mulVecLin, h])
  set g : GL n K := TauCeti.matrixLinearEquiv.symm e
  -- The matrix `g` acts on column vectors by `e`.
  have hg : (g : Matrix n n K).mulVecLin = e := LinearMap.ext fun x ↦ by
    have := TauCeti.matrixGeneralLinearEquiv_apply g x
    rw [← MulEquiv.trans_apply, MulEquiv.apply_symm_apply] at this
    rw [mulVecLin_apply, ← this, LinearEquiv.coe_toLinearMap]
  refine ⟨g, toLin'.injective ?_⟩
  rw [mulVecLin_mul, mulVecLin_mul, toLin'_apply', toLin'_apply', toLin'_apply', hg]
  exact he

end Matrix
