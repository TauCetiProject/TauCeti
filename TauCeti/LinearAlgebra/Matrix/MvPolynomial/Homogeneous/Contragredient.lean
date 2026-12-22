/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Action

/-!
# Inverse-left substitution on rectangular forms

The action on homogeneous polynomials given by `P(Z) ↦ P(g⁻¹ * Z * h)` is obtained
from the transpose-left action by precomposing its first factor with inverse transpose.
The generic-matrix formula describes this action even when evaluation at points is not
injective on polynomials; `eval_rectangularHomogeneousMatrixRepInvLeft` gives the pointwise
formula.
-/

public section

open Matrix MvPolynomial

namespace TauCeti

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The representation on degree-`d` rectangular forms with inverse-left and ordinary right
substitution. -/
noncomputable def rectangularHomogeneousMatrixRepInvLeft (d : ℕ) :
    Representation R (GL m R × GL n R) (homogeneousSubmodule (m × n) R d) :=
  (rectangularHomogeneousMatrixRep d).comp
    (GeneralLinearGroup.inverseTranspose.toMonoidHom.prodMap (MonoidHom.id _))

/-- The inverse-left action is the pullback of the transpose-left action by inverse transpose
on the first factor. -/
theorem rectangularHomogeneousMatrixRepInvLeft_def (d : ℕ) :
    rectangularHomogeneousMatrixRepInvLeft (m := m) (n := n) (R := R) d =
      (rectangularHomogeneousMatrixRep d).comp
        (GeneralLinearGroup.inverseTranspose.toMonoidHom.prodMap (MonoidHom.id _)) :=
  (rfl)

/-- The action on the underlying polynomial substitutes `g⁻¹ * Z * h` for the generic matrix. -/
@[simp] theorem coe_rectangularHomogeneousMatrixRepInvLeft_apply {d : ℕ} (g : GL m R × GL n R)
    (P : homogeneousSubmodule (m × n) R d) :
    (rectangularHomogeneousMatrixRepInvLeft d g P : MvPolynomial (m × n) R) =
      aeval (fun p ↦
        (((g.1⁻¹ : GL m R) : Matrix m m R).map C * mvPolynomialX m n R *
          (g.2 : Matrix n n R).map C : Matrix m n (MvPolynomial (m × n) R)) p.1 p.2)
        (P : MvPolynomial (m × n) R) := by
  simp [rectangularHomogeneousMatrixRepInvLeft_def, polynomialAction_kronecker]

/-- Evaluating the inverse-left action at a matrix `Z` evaluates the original form at
`g⁻¹ * Z * h`. -/
theorem eval_rectangularHomogeneousMatrixRepInvLeft {d : ℕ} (g : GL m R × GL n R)
    (P : homogeneousSubmodule (m × n) R d) (Z : Matrix m n R) :
    eval (Function.uncurry Z) (rectangularHomogeneousMatrixRepInvLeft d g P) =
      eval (Function.uncurry (((g.1⁻¹ : GL m R) : Matrix m m R) * Z * (g.2 : Matrix n n R))) P := by
  rw [rectangularHomogeneousMatrixRepInvLeft_def, MonoidHom.comp_apply,
    eval_rectangularHomogeneousMatrixRep]
  simp

end TauCeti
