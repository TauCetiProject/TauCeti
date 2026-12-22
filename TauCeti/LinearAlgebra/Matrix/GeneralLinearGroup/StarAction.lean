/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# General linear groups acting through the conjugate transpose

Over a semiring `R` with involution, `GL_m(R) × GL_p(R)` acts on the `m × p` matrices by
`(g, a) • X = g X aᴴ`. Over a ring, `GL_p(R)` acts on the hermitian `p × p` matrices by
`a • h = a h aᴴ`.
These are the actions by which a Levi subgroup of a unitary group conjugates the unipotent radical
of its parabolic subgroup. Both are additive.

They are definitions and not instances, because `GL_m(R)` and `GL_p(R)` act on matrices in other
ways; use them with `attribute [local instance]`.

## Main definitions

* `Matrix.GeneralLinearGroup.mulConjTransposeAction`: the action `(g, a) • X = g X aᴴ`.
* `Matrix.GeneralLinearGroup.selfAdjointConjAction`: the action `a • h = a h aᴴ` on hermitian
  matrices.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

section Rectangular

variable [Semiring R] [StarRing R]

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

end Rectangular

section Hermitian

variable [Ring R] [StarRing R]

/-- `GL_p(R)` acts on the hermitian `p × p` matrices by `a • h = a h aᴴ`. -/
abbrev selfAdjointConjAction : DistribMulAction (GL p R) (selfAdjoint (Matrix p p R)) where
  smul a h := ⟨(a : Matrix p p R) * h * (a : Matrix p p R)ᴴ, h.property.conjugate _⟩
  one_smul h := Subtype.ext (by simp [HSMul.hSMul])
  mul_smul a b h := Subtype.ext (by simp [HSMul.hSMul, Matrix.mul_assoc])
  smul_zero a := Subtype.ext (by simp [HSMul.hSMul])
  smul_add a h h' := Subtype.ext (by simp [HSMul.hSMul, Matrix.mul_add, Matrix.add_mul])

attribute [local instance] selfAdjointConjAction in
/-- `a` acts on the hermitian matrices by `h ↦ a h aᴴ`. -/
@[simp]
theorem coe_selfAdjointConjAction_smul (a : GL p R) (h : selfAdjoint (Matrix p p R)) :
    ((a • h : selfAdjoint (Matrix p p R)) : Matrix p p R) =
      (a : Matrix p p R) * h * (a : Matrix p p R)ᴴ :=
  (rfl)

end Hermitian

end Matrix.GeneralLinearGroup
