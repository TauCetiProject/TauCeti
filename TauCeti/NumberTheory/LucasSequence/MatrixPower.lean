/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.NumberTheory.LucasSequence.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Powers of a `2 × 2` matrix through Lucas sequences

Let `A` be a `2 × 2` matrix over a commutative ring, and write `Uₙ` for the Lucas sequence
`TauCeti.lucasU (tr A) (det A) n` of the first kind. By the Cayley–Hamilton recurrence
(`Matrix.pow_add_two_fin_two`) the powers of `A` are `A ^ (n + 1) = Uₙ₊₁ • A - (det A * Uₙ) • 1`. So
`A ^ m` is a scalar matrix when `Uₘ = 0`, and the determinants of two points `A ^ i v`, `A ^ j v` of
an orbit are multiples of the determinant of `A v` and `v`.

## Main results

* `Matrix.pow_add_one_eq_lucasU_smul_sub_fin_two`:
  `A ^ (n + 1) = Uₙ₊₁ • A - (det A * Uₙ) • 1`.
* `Matrix.pow_eq_lucasU_smul_one_fin_two`: if `Uₘ = 0`, then `A ^ m = Uₘ₊₁ • 1`.
* `Matrix.det_of_pow_mulVec_pow_mulVec_eq_lucasU`: the determinants of two points of an orbit.
-/

public section

open TauCeti

namespace Matrix

variable {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)

/-- The positive powers of a `2 × 2` matrix `A` are the combinations
`A ^ (n + 1) = Uₙ₊₁ • A - (det A * Uₙ) • 1`, with the Lucas sequence `Uₙ` at the trace and the
determinant of `A`. -/
theorem pow_add_one_eq_lucasU_smul_sub_fin_two (n : ℕ) :
    A ^ (n + 1) = lucasU A.trace A.det (n + 1) • A - (A.det * lucasU A.trace A.det n) • 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using pow_add_two_fin_two A 0
  | more n h₀ h₁ =>
    rw [pow_add_two_fin_two, h₀, h₁, lucasU_add_two _ _ (n + 1), lucasU_add_two _ _ n]
    module

variable {A} in
/-- If the Lucas sequence `Uₙ` at the trace and the determinant of a `2 × 2` matrix `A` vanishes at
`m`, then `A ^ m` is the scalar matrix `Uₘ₊₁ • 1`. -/
theorem pow_eq_lucasU_smul_one_fin_two {m : ℕ} (hm : lucasU A.trace A.det m = 0) :
    A ^ m = lucasU A.trace A.det (m + 1) • 1 := by
  cases m with
  | zero => simp
  | succ k => simp [pow_add_one_eq_lucasU_smul_sub_fin_two, lucasU_add_two, hm]

/-- For a `2 × 2` matrix `A` and a vector `v`, the determinant with rows `A ^ (a + b) v` and
`A ^ b v` is `(det A) ^ b * Uₐ` times the determinant with rows `A v` and `v`, with the Lucas
sequence `Uₙ` at the trace and the determinant of `A`. -/
theorem det_of_pow_mulVec_pow_mulVec_eq_lucasU (v : Fin 2 → R) (a b : ℕ) :
    (of ![A ^ (a + b) *ᵥ v, A ^ b *ᵥ v]).det =
      A.det ^ b * lucasU A.trace A.det a * (of ![A *ᵥ v, v]).det := by
  rw [add_comm a b, pow_add, ← mulVec_mulVec, det_of_mulVec_mulVec, det_pow, mul_assoc]
  congr 1
  cases a with
  | zero => simp [det_fin_two, mul_comm]
  | succ k =>
    rw [pow_add_one_eq_lucasU_smul_sub_fin_two]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, det_fin_two, of_apply, cons_val_zero,
      cons_val_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Matrix
