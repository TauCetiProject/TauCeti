/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Chebyshev

/-!
# Powers of a matrix of determinant one through quantum integers

Let `A` be a `2 × 2` matrix of determinant one over a commutative ring, and write `[n]` for the
quantum integer `TauCeti.qInt R (tr A) n`. The formula for the powers of `A` through Chebyshev
polynomials (`Matrix.SpecialLinearGroup.coe_zpow_eq_chebyshevS_fin_two`) reads
`A ^ (n + 1) = [n + 1] • A - [n] • 1`. So `A ^ m` is a scalar matrix when `[m] = 0`, and the
determinants of two points `A ^ i v`, `A ^ j v` of an orbit are the multiples `[i - j]` of the
determinant of `A v` and `v`.

## Main results

* `Matrix.pow_add_one_eq_qInt_smul_sub_fin_two`: `A ^ (n + 1) = [n + 1] • A - [n] • 1`.
* `Matrix.pow_eq_qInt_smul_one_fin_two`: if `[m] = 0`, then `A ^ m = [m + 1] • 1`.
* `Matrix.det_of_pow_mulVec_pow_mulVec`: the determinants of two points of an orbit.
-/

public section

open TauCeti
open scoped MatrixGroups

namespace Matrix

variable {R : Type*} [CommRing R] {A : Matrix (Fin 2) (Fin 2) R}

/-- The positive powers of a `2 × 2` matrix `A` of determinant one are the combinations
`A ^ (n + 1) = [n + 1] • A - [n] • 1`, with the quantum integers at the trace of `A`. -/
theorem pow_add_one_eq_qInt_smul_sub_fin_two (hA : A.det = 1) (n : ℕ) :
    A ^ (n + 1) = qInt R A.trace (n + 1) • A - qInt R A.trace n • 1 := by
  obtain ⟨B, rfl⟩ : ∃ B : SL(2, R), (B : Matrix (Fin 2) (Fin 2) R) = A := ⟨⟨A, hA⟩, rfl⟩
  have h := SpecialLinearGroup.coe_zpow_eq_chebyshevS_fin_two B (n + 1 : ℕ)
  have e : ((n + 1 : ℕ) : ℤ) - 2 = n - 1 := by omega
  rwa [_root_.zpow_natCast, SpecialLinearGroup.coe_pow, e, ← qInt_def, ← qInt_def] at h

/-- If the quantum integer `[m]` at the trace of a `2 × 2` matrix `A` of determinant one vanishes,
then `A ^ m` is the scalar matrix `[m + 1] • 1`. Here `[m + 1]² = 1`
(`TauCeti.qInt_add_one_sq_of_qInt_eq_zero`). -/
theorem pow_eq_qInt_smul_one_fin_two (hA : A.det = 1) {m : ℕ} (hm : qInt R A.trace m = 0) :
    A ^ m = qInt R A.trace (m + 1) • 1 := by
  cases m with
  | zero => simp
  | succ k => rw [pow_add_one_eq_qInt_smul_sub_fin_two hA, qInt_add_two, hm]; simp

/-- For a `2 × 2` matrix `A` of determinant one and a vector `v`, the determinant with rows
`A ^ (a + b) v` and `A ^ b v` is `[a]` times the determinant with rows `A v` and `v`, with the
quantum integer `[a]` at the trace of `A`. -/
theorem det_of_pow_mulVec_pow_mulVec (hA : A.det = 1) (v : Fin 2 → R) (a b : ℕ) :
    (of ![A ^ (a + b) *ᵥ v, A ^ b *ᵥ v]).det = qInt R A.trace a * (of ![A *ᵥ v, v]).det := by
  rw [add_comm, pow_add, ← mulVec_mulVec, det_of_mulVec_mulVec, det_pow, hA, one_pow, one_mul]
  cases a with
  | zero => simp [det_fin_two, mul_comm]
  | succ k =>
    rw [pow_add_one_eq_qInt_smul_sub_fin_two hA]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, det_fin_two, of_apply, cons_val_zero,
      cons_val_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Matrix
