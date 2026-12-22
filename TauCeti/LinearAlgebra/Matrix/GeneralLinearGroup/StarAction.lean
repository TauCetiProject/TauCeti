/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# General linear groups acting through the conjugate transpose

Over a semiring `R` with involution, `GL_m(R) × GL_p(R)` acts additively on the `m × p` matrices by
`(g, a) • X = g X aᴴ`. This is how a Levi subgroup of a unitary group conjugates the off-diagonal
coordinate of the unipotent radical of its parabolic subgroup. On the hermitian coordinate it acts
by `h ↦ a h aᴴ`, which is `selfAdjoint.unitsConjAction` for the ring of matrices.

The action is a definition and not an instance, because `GL_m(R)` and `GL_p(R)` act on matrices in
other ways; use it with `attribute [local instance]`.

## Main definitions

* `Matrix.GeneralLinearGroup.mulConjTransposeAction`: the action `(g, a) • X = g X aᴴ`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Semiring R]
  [StarRing R]

/-- `GL_m(R) × GL_p(R)` acts on the `m × p` matrices by `(g, a) • X = g X aᴴ`. -/
abbrev mulConjTransposeAction : DistribMulAction (GL m R × GL p R) (Matrix m p R) where
  smul x X := (x.1 : Matrix m m R) * X * (x.2 : Matrix p p R)ᴴ
  one_smul X := by simp [HSMul.hSMul]
  mul_smul x y X := by simp [HSMul.hSMul, Matrix.mul_assoc]
  smul_zero x := by simp [HSMul.hSMul]
  smul_add x X Y := by simp [HSMul.hSMul, Matrix.mul_add, Matrix.add_mul]

attribute [local instance] mulConjTransposeAction in
/-- `(g, a)` acts on the `m × p` matrices by `X ↦ g X aᴴ`. -/
@[simp]
theorem mulConjTransposeAction_smul (x : GL m R × GL p R) (X : Matrix m p R) :
    x • X = (x.1 : Matrix m m R) * X * (x.2 : Matrix p p R)ᴴ :=
  (rfl)

end Matrix.GeneralLinearGroup
