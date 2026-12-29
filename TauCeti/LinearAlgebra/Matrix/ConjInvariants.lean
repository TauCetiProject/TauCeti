/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst

/-!
# Conjugation-invariant polynomial functions on square matrices

Polynomial functions on the square matrices `Matrix n n R` are `MvPolynomial (n × n) R`: the
variable `X (i, j)` is the entry `Z i j`, and a matrix is evaluated through `fun p => Z p.1 p.2`.
This file defines the subalgebra of those whose values at `R`-points are invariant under
conjugation `g • Z = g * Z * g⁻¹` by `GL n R`. Over an infinite field this is the invariant ring
of the adjoint quotient of `gl_n`; over a finite ring it can be strictly larger, since a nonzero
polynomial may vanish at every `R`-point.

## Main definitions

* `TauCeti.Matrix.conjInvariants`: the polynomial functions on square matrices whose values at
  `R`-points are invariant under conjugation.

## Main results

* `TauCeti.Matrix.mem_conjInvariants_iff_forall_gl`: over an infinite field, invariance may be
  tested at the invertible matrices.
-/

public section

open MvPolynomial

namespace TauCeti.Matrix

variable (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]

/-- The polynomial functions on square matrices whose values at `R`-points are invariant under
conjugation `g • Z = g * Z * g⁻¹` by `GL n R`. This is invariance at points, not as polynomials:
over an infinite field the two agree, but over a finite ring this subalgebra can be larger. -/
def conjInvariants : Subalgebra R (MvPolynomial (n × n) R) where
  carrier := {Q | ∀ (g : GL n R) (Z : Matrix n n R),
    eval (fun p => ((g : Matrix n n R) * Z * (g⁻¹ : GL n R)) p.1 p.2) Q =
      eval (fun p => Z p.1 p.2) Q}
  mul_mem' hP hQ g Z := by simp only [map_mul, hP g Z, hQ g Z]
  add_mem' hP hQ g Z := by simp only [map_add, hP g Z, hQ g Z]
  algebraMap_mem' c g Z := by simp

variable {R n}

/-- Membership in `TauCeti.Matrix.conjInvariants`, unfolded. -/
theorem mem_conjInvariants_iff {Q : MvPolynomial (n × n) R} :
    Q ∈ conjInvariants R n ↔ ∀ (g : GL n R) (Z : Matrix n n R),
      eval (fun p => ((g : Matrix n n R) * Z * (g⁻¹ : GL n R)) p.1 p.2) Q =
        eval (fun p => Z p.1 p.2) Q :=
  Iff.rfl

/-- Over an infinite field, a polynomial function on square matrices is conjugation invariant as
soon as its values at the invertible matrices are. -/
theorem mem_conjInvariants_iff_forall_gl {K : Type*} [Field K] [Infinite K]
    {Q : MvPolynomial (n × n) K} :
    Q ∈ conjInvariants K n ↔ ∀ g h : GL n K,
      eval (fun p => (g * h * g⁻¹ : GL n K) p.1 p.2) Q = eval (fun p => h p.1 p.2) Q := by
  refine ⟨fun hQ g h => by simpa using mem_conjInvariants_iff.1 hQ g h, fun hQ => ?_⟩
  refine mem_conjInvariants_iff.2 fun g Z => ?_
  -- Evaluating the polynomial `Z ↦ Q (g * Z * g⁻¹)`.
  have heval (Y : Matrix n n K) :
      eval (fun p => Y p.1 p.2) (Matrix.mvPolynomialSubst (g : Matrix n n K) (g⁻¹ : GL n K) Q) =
        eval (fun p => ((g : Matrix n n K) * Y * (g⁻¹ : GL n K)) p.1 p.2) Q := by
    simp only [← coe_aeval_eq_eval, RingHom.coe_coe, Matrix.aeval_mvPolynomialSubst,
      Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]
  have hsubst : Matrix.mvPolynomialSubst (g : Matrix n n K) (g⁻¹ : GL n K) Q = Q :=
    eq_of_eval_eq_on_gl fun h => by rw [heval, ← hQ g h, Units.val_mul, Units.val_mul]
  rw [← heval, hsubst]

end TauCeti.Matrix
