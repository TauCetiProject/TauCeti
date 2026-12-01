/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Adjointness of row substitutions for the jet pairing

Left multiplication on a matrix of variables acts on each column independently. Its action on
polynomials transfers across the jet pairing by transposing the matrix that acts on the rows.
This includes substitutions that change the number of rows.
-/

public section

open Matrix MvPolynomial
open scoped Kronecker

namespace Matrix

/-- On the full array of variables, left matrix multiplication is the linear substitution with
matrix `z ⊗ₖ 1`, acting independently on each column. -/
theorem mvPolynomialMulLeft_eq_aeval_kronecker_one {R m m' n : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq n] (z : Matrix m' m R) :
    mvPolynomialMulLeft (n := n) z = aeval (z ⊗ₖ (1 : Matrix n n R)).toMvPolynomial := by
  refine MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ ?_
  simp [toMvPolynomial, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
    ← C_mul_X_eq_monomial, apply_ite C, ite_mul]

/-- In the polynomial jet pairing, row substitution by `z` on the second polynomial is adjoint
to row substitution by `zᵀ` on the first. -/
theorem jetPairing_mvPolynomialMulLeft {R m m' n : Type*} [CommRing R]
    [Fintype m] [Fintype m'] [Finite n] (z : Matrix m' m R)
    (p : MvPolynomial (m × n) R) (q : MvPolynomial (m' × n) R) :
    jetPairing p (mvPolynomialMulLeft z q : MvPowerSeries (m × n) R) =
      jetPairing (mvPolynomialMulLeft zᵀ p) (q : MvPowerSeries (m' × n) R) := by
  classical
  let _ := Fintype.ofFinite n
  rw [mvPolynomialMulLeft_eq_aeval_kronecker_one, ← MvPowerSeries.subst_coe_eq_coe_aeval,
    jetPairing_subst_toMvPolynomial, mvPolynomialMulLeft_eq_aeval_kronecker_one]
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

end Matrix
