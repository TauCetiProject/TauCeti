/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Conj.Act
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Squared trace on `PSL(2, R)`

The square of the trace on `SL(2, R)` descends to `PSL(2, R)` over a commutative ring `R`.
Representatives of the same class differ by multiplication by a central scalar of square one.

## Main declarations

* `Matrix.ProjectiveSpecialLinearGroup.traceSq` is the squared trace of a representative.
* `Matrix.ProjectiveSpecialLinearGroup.traceSq_mk` computes it on a representative.
* `Matrix.ProjectiveSpecialLinearGroup.traceSq_one`, `traceSq_inv`, `traceSq_conj` and
  `traceSq_conj'` give its value at the identity and invariance under inversion and conjugation.
* `Matrix.ProjectiveSpecialLinearGroup.four_lt_traceSq_mk_iff` identifies the squared trace
  exceeding `4` with the absolute trace of a representative exceeding `2` in an ordered ring.
-/

public section

open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The squared trace of a lift of an element of `PSL(2, R)` to `SL(2, R)`. -/
def traceSq : PSL(2, R) → R :=
  Quotient.lift (fun A : SL(2, R) ↦ (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2)
    fun A B h ↦ by
      obtain ⟨r, hr, hrAB⟩ :=
        SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.leftRel_apply.1 h)
      have hr2 : r ^ 2 = 1 := by simpa only [Fintype.card_fin] using hr
      have hB : (B : Matrix (Fin 2) (Fin 2) R) = r • (A : Matrix (Fin 2) (Fin 2) R) := calc
        _ = ((A * (A⁻¹ * B) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
          rw [mul_inv_cancel_left]
        _ = _ := by
          rw [SpecialLinearGroup.coe_mul, ← hrAB, scalar_apply, ← smul_one_eq_diagonal,
            mul_smul_one]
      rw [hB, trace_smul, smul_eq_mul, mul_pow, hr2, one_mul]

/-- The squared projective trace is the squared trace of any representative. -/
@[simp]
theorem traceSq_mk (A : SL(2, R)) :
    traceSq (A : PSL(2, R)) = (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 :=
  (rfl)

/-- The identity of `PSL(2, R)` has squared trace `4`. -/
@[simp]
theorem traceSq_one : traceSq (1 : PSL(2, R)) = 4 := by
  rw [← QuotientGroup.mk_one, traceSq_mk, SpecialLinearGroup.coe_one]
  norm_num

/-- The squared projective trace is invariant under inversion. -/
@[simp]
theorem traceSq_inv (g : PSL(2, R)) : traceSq g⁻¹ = traceSq g := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [← QuotientGroup.mk_inv, traceSq_mk, traceSq_mk, SpecialLinearGroup.trace_inv_fin_two]

/-- The squared projective trace is invariant under conjugation. -/
@[simp]
theorem traceSq_conj (g h : PSL(2, R)) : traceSq (g * h * g⁻¹) = traceSq h := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  induction h using QuotientGroup.induction_on with | H B => ?_
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    traceSq_mk, traceSq_mk, SpecialLinearGroup.trace_mul_mul_inv]

/-- The squared projective trace is invariant under conjugation with the inverse on the left. -/
@[simp]
theorem traceSq_conj' (g h : PSL(2, R)) : traceSq (g⁻¹ * h * g) = traceSq h := by
  simpa only [inv_inv] using traceSq_conj g⁻¹ h

/-- The squared projective trace exceeds `4` exactly when the absolute trace of a representative
exceeds `2`. -/
theorem four_lt_traceSq_mk_iff [LinearOrder R] [IsStrictOrderedRing R] (A : SL(2, R)) :
    4 < traceSq (A : PSL(2, R)) ↔ 2 < |(A : Matrix (Fin 2) (Fin 2) R).trace| := by
  rw [traceSq_mk, show (4 : R) = 2 ^ 2 by norm_num, sq_lt_sq, abs_of_pos zero_lt_two]

end Matrix.ProjectiveSpecialLinearGroup
