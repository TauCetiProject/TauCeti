/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Matrices of polynomials at an algebraically independent point

Let `P` be a matrix whose entries are polynomials over a commutative ring `R`. Its value at a point
`x` of a domain whose coordinates are algebraically independent over `R` is as nondegenerate as any
value of `P`: a set of rows which is linearly independent at some point `y`, with coordinates in a
nontrivial `R`-algebra, is linearly independent at `x`. If `P` is finite and the points have
coordinates in fields, the rank of `P` at `x` is the largest rank of `P` at any point. Indeed a
minor of `P` which is nonzero at `y` is a nonzero polynomial, so it does not vanish at `x`.

The matrix may have infinitely many rows and columns in the statement on independence.

## Main results

* `AlgebraicIndependent.linearIndepOn_row_map_aeval`: linear independence of a set of rows passes
  from any point to an algebraically independent one.
* `AlgebraicIndependent.linearIndepOn_row_map_aeval_iff`: so it is the same at any two
  algebraically independent points.
* `AlgebraicIndependent.rank_map_aeval_le`: the rank is largest at an algebraically independent
  point, for finite matrices and points with coordinates in fields.
-/

public section

open MvPolynomial

namespace AlgebraicIndependent

variable {R K L σ m n : Type*} [CommRing R]

section Domain

variable [CommRing K] [Algebra R K] [CommRing L] [Algebra R L] {x : σ → K}
  {P : Matrix m n (MvPolynomial σ R)} {s : Set m}

/-- A set of rows of a matrix of polynomials over `R` which is linearly independent at some point,
with coordinates in any nontrivial `R`-algebra, is linearly independent at every point of a domain
whose coordinates are algebraically independent over `R`. -/
theorem linearIndepOn_row_map_aeval [IsDomain K] [Nontrivial L] (hx : AlgebraicIndependent R x)
    {y : σ → L} (h : LinearIndepOn L (P.map (aeval y)).row s) :
    LinearIndepOn K (P.map (aeval x)).row s := by
  classical
  refine linearIndepOn_of_finite s fun t hts ht ↦ ?_
  have := ht.fintype
  -- Finitely many rows independent at `y` have a minor which is nonzero at `y`.
  obtain ⟨e, he⟩ := (h.mono hts).linearIndependent.exists_det_submatrix_ne_zero
    (A := (P.map (aeval y)).submatrix ((↑) : t → m) id)
  rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp] at he
  -- That minor is a nonzero polynomial, so it is nonzero at `x`.
  have hP : (P.submatrix ((↑) : t → m) e).det ≠ 0 :=
    Matrix.det_submatrix_ne_zero_of_map (aeval y).toRingHom he
  have hdet : ((P.map (aeval x)).submatrix ((↑) : t → m) e).det ≠ 0 :=
    (Matrix.det_submatrix_map_ne_zero_iff (f := (aeval (R := R) x).toRingHom)
      (algebraicIndependent_iff_injective_aeval.1 hx)).2 hP
  exact .of_comp (LinearMap.funLeft K K e) (Matrix.linearIndependent_rows_of_det_ne_zero hdet)

/-- The linearly independent sets of rows of a matrix of polynomials over `R` are the same at any
two points of domains whose coordinates are algebraically independent over `R`. -/
theorem linearIndepOn_row_map_aeval_iff [IsDomain K] [IsDomain L] (hx : AlgebraicIndependent R x)
    {y : σ → L} (hy : AlgebraicIndependent R y) :
    LinearIndepOn K (P.map (aeval x)).row s ↔ LinearIndepOn L (P.map (aeval y)).row s :=
  ⟨hy.linearIndepOn_row_map_aeval, hx.linearIndepOn_row_map_aeval⟩

end Domain

/-- The rank of a matrix of polynomials over `R` at a point whose coordinates are algebraically
independent over `R` is at least its rank at any other point. -/
theorem rank_map_aeval_le [Field K] [Algebra R K] [Field L] [Algebra R L] [Finite m] [Finite n]
    {x : σ → K} (hx : AlgebraicIndependent R x) (P : Matrix m n (MvPolynomial σ R)) (y : σ → L) :
    (P.map (aeval y)).rank ≤ (P.map (aeval x)).rank := by
  refine P.rank_map_le_rank_map_of_ker_le (aeval y).toRingHom (aeval x).toRingHom fun q hq ↦ ?_
  rw [hx.eq_zero_of_aeval_eq_zero q hq]
  exact zero_mem _

end AlgebraicIndependent
