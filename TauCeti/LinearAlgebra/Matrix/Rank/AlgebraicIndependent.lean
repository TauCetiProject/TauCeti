/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation
import TauCeti.LinearAlgebra.Matrix.Rank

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
  -- The kernel of evaluation at `x` is zero, so it lies in the kernel of evaluation at `y`.
  have hker : RingHom.ker (aeval (R := R) x).toRingHom ≤ RingHom.ker (aeval (R := R) y).toRingHom :=
    (algebraicIndependent_iff_ker_eq_bot.1 hx).trans_le bot_le
  exact LinearIndependent.map_of_ker_le hker (v := fun (i : s) j ↦ P i j) h.linearIndependent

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
    (P.map (aeval y)).rank ≤ (P.map (aeval x)).rank :=
  P.rank_map_le_rank_map_of_ker_le (aeval y).toRingHom (aeval x).toRingHom
    ((algebraicIndependent_iff_ker_eq_bot.1 hx).trans_le bot_le)

end AlgebraicIndependent
