/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Logic.Embedding.Basic

/-!
# The point datum of an embedding of index types

For an injection `f : a ↪ a'` and a ring `R` (in applications the residues `Ô / 𝔪 Ô` of a
modulus `𝔪`), the matrix of `f` is `(1 : Matrix a' a' R).submatrix id f`, with entry `1` at
`(f j, j)` and `0` elsewhere. The *point datum* of `f` is the indicator function of this matrix
among the functions `a' × a → R`. Fed to `TauCeti.WeilData.modDatum` for a pair of hermitian spaces
indexed by `a` and `a'`, it is the finite datum of the lifts along the rows of the triangle of a
theta-lift chain.

## Main definitions

* `TauCeti.ThetaLift.pointDatum`: the indicator function of the matrix of `f`.

## Attribution

Adapted from `New.Exchange.pointDatum` in `src/New/Determinant/Chain/SquareLaw.lean`, with the
matrix `New.inclMatrix` of `src/Lib/General/Groups/CongruenceSubgroups.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
larger index type is `a ⊕ b` and the matrix is that of `Sum.inl`; here any injection is allowed,
since the index types of the nodes of a grid are not sums of this shape.
-/

public section

noncomputable section

namespace TauCeti.ThetaLift

variable (R : Type*) [Zero R] [One R] {a a' : Type*} [DecidableEq a']

open scoped Classical in
/-- The **point datum** of an injection `f : a ↪ a'` over `R`: the indicator function
(`Pi.single`) of the matrix `(1 : Matrix a' a' R).submatrix id f` of `f`, with entry `1` at
`(f j, j)` and `0` elsewhere, among the functions `a' × a → R`. -/
def pointDatum (f : a ↪ a') : (a' × a → R) → ℂ :=
  Pi.single (Function.uncurry ((1 : Matrix a' a' R).submatrix id f)) 1

variable {R}

/-- The point datum is `1` at the matrix of `f`. -/
@[simp] theorem pointDatum_uncurry_submatrix_one (f : a ↪ a') :
    pointDatum R f (Function.uncurry ((1 : Matrix a' a' R).submatrix id f)) = 1 := by
  simp [pointDatum]

/-- The point datum vanishes away from the matrix of `f`. -/
@[simp] theorem pointDatum_of_ne (f : a ↪ a') {y : a' × a → R}
    (hy : y ≠ Function.uncurry ((1 : Matrix a' a' R).submatrix id f)) : pointDatum R f y = 0 := by
  simp [pointDatum, hy]

end TauCeti.ThetaLift
