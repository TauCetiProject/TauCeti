/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PicardGroup
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.LinearAlgebra.End.Idempotent
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Conjugacy of idempotent matrices of equal rank

Two idempotent square matrices over a field with the same rank are conjugate by an invertible
matrix (`Matrix.exists_semiconjBy_of_isIdempotentElem`). This is the matrix form of
`Module.End.exists_linearEquiv_semiconjBy_of_isIdempotentElem`, transported along the action of
matrices on column vectors.

Over a commutative ring with trivial Picard group, such as a local ring, an idempotent `2 × 2`
matrix `p` of trace one is conjugate to `diag(1, 0)`
(`Matrix.exists_semiconjBy_of_isIdempotentElem_of_trace_eq_one`). This is the matrix form of
`LinearMap.isIdempotentElem_and_trace_eq_one_iff_exists_basis_toMatrix_eq`, obtained by changing
basis from the standard basis of column vectors.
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
  rw [toLin'_apply', toLin'_apply', mulVecLin_mul, mulVecLin_mul, hg]
  exact he

end Matrix

namespace Matrix

variable {R : Type*} [CommRing R] [Subsingleton (CommRing.Pic R)]

/-- Over a commutative ring with trivial Picard group (for instance a local ring), an idempotent
`2 × 2` matrix `p` of trace one is conjugate to `diag(1, 0)`: `g * p = diag(1, 0) * g` for some
invertible `g`. This is the matrix form of
`LinearMap.isIdempotentElem_and_trace_eq_one_iff_exists_basis_toMatrix_eq`. -/
theorem exists_semiconjBy_of_isIdempotentElem_of_trace_eq_one {p : Matrix (Fin 2) (Fin 2) R}
    (hp : IsIdempotentElem p) (h : p.trace = 1) :
    ∃ g : GL (Fin 2) R, SemiconjBy (g : Matrix (Fin 2) (Fin 2) R) p !![1, 0; 0, 0] := by
  -- Over the zero ring all matrices are equal; otherwise column vectors have rank two.
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨1, Subsingleton.elim _ _⟩
  set e := Pi.basisFun R (Fin 2)
  obtain ⟨b, hb⟩ := (LinearMap.isIdempotentElem_and_trace_eq_one_iff_exists_basis_toMatrix_eq
    (Module.finrank_fin_fun R) (P := toLin e e p)).mp ⟨by
      rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin_mul, hp.eq], by rw [trace_toLin_eq, h]⟩
  -- The change of basis from `e` to `b` conjugates `p` into its matrix in `b`.
  have hconj := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix e b e b
    (toLin e e p)
  rw [hb, LinearMap.toMatrix_toLin] at hconj
  refine ⟨⟨b.toMatrix e, e.toMatrix b, b.toMatrix_mul_toMatrix_flip e,
    e.toMatrix_mul_toMatrix_flip b⟩, ?_⟩
  rw [SemiconjBy, ← hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    b.toMatrix_mul_toMatrix_flip e, Matrix.one_mul]

end Matrix
