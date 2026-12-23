/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Matrices acting through the conjugate transpose

Over a semiring `R` with involution, pairs `(g, a)` of an `m × m` and a `p × p` matrix act on the
`m × p` matrices by `(g, a) • X = g X aᴴ`. The action is additive in `X`. For invertible `g` and `a`
this is how a Levi subgroup of a unitary group conjugates the off-diagonal coordinate of the
unipotent radical of its parabolic subgroup. On the hermitian coordinate it acts by `h ↦ a h aᴴ`,
which is `selfAdjoint.conjugateAction` for the ring of matrices.

The action is a definition and not an instance, because pairs of matrices act on matrices in other
ways; use it with `attribute [local instance]`.

## Main definitions

* `Matrix.mulConjTransposeAction`: the action `(g, a) • X = g X aᴴ`.
-/

public section

namespace Matrix

variable {R m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Semiring R]
  [StarRing R]

/-- Pairs `(g, a)` of square matrices act on the `m × p` matrices by `(g, a) • X = g X aᴴ`. -/
abbrev mulConjTransposeAction :
    DistribMulAction (Matrix m m R × Matrix p p R) (Matrix m p R) where
  smul x X := x.1 * X * x.2ᴴ
  -- Each law is stated by the formula for `smul`.
  one_smul X := (by simp : (1 : Matrix m m R) * X * (1 : Matrix p p R)ᴴ = X)
  mul_smul x y X := (by simp [Matrix.mul_assoc] :
    x.1 * y.1 * X * (x.2 * y.2)ᴴ = x.1 * (y.1 * X * y.2ᴴ) * x.2ᴴ)
  smul_zero x := (by simp : x.1 * (0 : Matrix m p R) * x.2ᴴ = 0)
  smul_add x X Y := (by simp [Matrix.mul_add, Matrix.add_mul] :
    x.1 * (X + Y) * x.2ᴴ = x.1 * X * x.2ᴴ + x.1 * Y * x.2ᴴ)

attribute [local instance] mulConjTransposeAction in
/-- `(g, a)` acts on the `m × p` matrices by `X ↦ g X aᴴ`. -/
@[simp]
theorem mulConjTransposeAction_smul (x : Matrix m m R × Matrix p p R) (X : Matrix m p R) :
    x • X = x.1 * X * x.2ᴴ :=
  (rfl)

end Matrix
