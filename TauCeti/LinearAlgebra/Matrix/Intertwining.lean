/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Intertwining matrix powers

A rectangular matrix intertwining two square matrices also intertwines their powers. If it acts
injectively on column vectors, then multiplying by it preserves and reflects the equations
`X J = J A`, `Y J = J B` and `X² J = ε J` describing two square matrices on the column space of `J`.

## Main results

* `Matrix.pow_mul_eq_mul_pow_of_mul_eq_mul`: an intertwiner intertwines powers.
* `Matrix.mul_eq_mul_and_sq_mul_eq_smul_iff_of_mul_eq_mul`: an injective change of coordinates `P`
  replaces `J` by `P J` and keeps `A`, `B` and `ε`.
-/

public section

namespace Matrix

/-- A rectangular intertwiner between two matrices intertwines their natural powers. -/
theorem pow_mul_eq_mul_pow_of_mul_eq_mul {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Semiring R]
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} (h : A * X = X * B) (k : ℕ) :
    A ^ k * X = X * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

/-- **Change of coordinates.** Let `P` act injectively on column vectors and satisfy `P X = X' P`
and `P Y = Y' P`. Then `P J` satisfies the equations `X' (P J) = (P J) A`, `Y' (P J) = (P J) B` and
`X'² (P J) = ε (P J)` exactly when `J` satisfies them for `X` and `Y`. An invertible `P` is the case
of a change of basis. -/
theorem mul_eq_mul_and_sq_mul_eq_smul_iff_of_mul_eq_mul {R S l m n : Type*} [Semiring R]
    [Monoid S] [DistribMulAction S R] [SMulCommClass S R R] [Fintype l] [DecidableEq l] [Fintype m]
    [Fintype n] [DecidableEq n] (J : Matrix n m R) {X Y : Matrix n n R} {X' Y' : Matrix l l R}
    {P : Matrix l n R}
    (hP : Function.Injective P.mulVec) (hX : P * X = X' * P) (hY : P * Y = Y' * P)
    (A B : Matrix m m R) (ε : S) :
    (X' * (P * J) = P * J * A ∧ Y' * (P * J) = P * J * B ∧ X' ^ 2 * (P * J) = ε • (P * J)) ↔
      X * J = J * A ∧ Y * J = J * B ∧ X ^ 2 * J = ε • J := by
  have hcancel {M N : Matrix n m R} : P * M = P * N ↔ M = N :=
    ⟨mul_left_cancel_of_mulVec_injective hP, congrArg (P * ·)⟩
  -- Each equation for `P J` is `P` times the corresponding equation for `J`.
  have hmul {M : Matrix n n R} {M' : Matrix l l R} (h : P * M = M' * P) :
      M' * (P * J) = P * (M * J) := by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc]
  rw [hmul hX, hmul hY, hmul (pow_mul_eq_mul_pow_of_mul_eq_mul hX.symm 2).symm, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_smul, hcancel, hcancel, hcancel]

end Matrix
