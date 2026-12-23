/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Powers in `SL(2, R)` through Chebyshev polynomials

Over a commutative ring `R`, an element `A ∈ SL(2, R)` satisfies `A + A⁻¹ = tr A • 1`, so its
integer powers obey the recurrence `A ^ (n + 1) + A ^ (n - 1) = tr A • A ^ n`. This is the
recurrence of Mathlib's rescaled Chebyshev polynomials of the second kind
`Polynomial.Chebyshev.S` (with `S_n(2 cos θ) sin θ = sin ((n + 1) θ)`), and for every `n : ℤ`

`A ^ n = S_{n - 1}(tr A) • A - S_{n - 2}(tr A) • 1`.

Taking traces gives `tr (A ^ n) = C_n(tr A)` with the rescaled Chebyshev polynomials of the first
kind `Polynomial.Chebyshev.C` (with `C_n(2 cos θ) = 2 cos (n θ)`), and, when `2` is invertible,
`tr (A ^ n) = 2 T_n(tr A / 2)`. No division by `2` is needed for the first two formulas, so they
hold over every commutative ring, including in characteristic two. They express the trace of a
power of a word in `SL(2, R)` through the trace of the word, as needed to compute trace
polynomials of words and the traces of the elements of a character variety of `SL(2)`.

## Main results

* `Matrix.SpecialLinearGroup.coe_zpow_add_one_add_coe_zpow_sub_one_fin_two`: the recurrence
  `A ^ (n + 1) + A ^ (n - 1) = tr A • A ^ n`.
* `Matrix.SpecialLinearGroup.coe_zpow_eq_chebyshevS_fin_two`:
  `A ^ n = S_{n - 1}(tr A) • A - S_{n - 2}(tr A) • 1`.
* `Matrix.SpecialLinearGroup.coe_zpow_mul_sub_mul_eq_smul_fin_two`: if `w A - B w = q • (A - B)`
  for `w ∈ SL(2, R)`, then `w ^ n A - B w ^ n = (S_{n - 1}(tr w) q - S_{n - 2}(tr w)) • (A - B)`.
* `Matrix.SpecialLinearGroup.trace_zpow_eq_chebyshevC_fin_two`: `tr (A ^ n) = C_n(tr A)`.
* `Matrix.SpecialLinearGroup.trace_zpow_eq_two_mul_chebyshevT_fin_two`: when `2` is invertible,
  `tr (A ^ n) = 2 T_n(tr A / 2)`.

## References

* M. L. Macasieb, K. L. Petersen, R. M. van Luijk, *On character varieties of two-bridge knot
  groups*, Proc. Lond. Math. Soc. (3) 103 (2011), Definition 3.1 and equation (10) in the proof of
  Proposition 3.7 (the powers of a matrix of determinant one).
* H. Vogt, *Sur les invariants fondamentaux des équations différentielles linéaires du second
  ordre*, Ann. Sci. École Norm. Sup. (3) 6 (1889), supplement, S3–S71, n° 1, formula (3) (the
  trace of a power).
-/

public section

open Polynomial
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The integer powers of `A ∈ SL(2, R)` satisfy `A ^ (n + 1) + A ^ (n - 1) = tr A • A ^ n`. -/
theorem coe_zpow_add_one_add_coe_zpow_sub_one_fin_two (A : SL(2, R)) (n : ℤ) :
    ((A ^ (n + 1) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) +
        ((A ^ (n - 1) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R).trace • ((A ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
  have hadd := congrArg (fun g : SL(2, R) => (g : Matrix (Fin 2) (Fin 2) R))
    (_root_.zpow_add_one A n)
  have hsub := congrArg (fun g : SL(2, R) => (g : Matrix (Fin 2) (Fin 2) R))
    (_root_.zpow_sub_one A n)
  simp only [coe_mul] at hadd hsub
  rw [hadd, hsub, ← mul_add, coe_add_coe_inv_fin_two, Matrix.mul_smul, mul_one]

/-- **Powers through Chebyshev polynomials**: for `A ∈ SL(2, R)` and every `n : ℤ`,
`A ^ n = S_{n - 1}(tr A) • A - S_{n - 2}(tr A) • 1`, with Mathlib's rescaled Chebyshev
polynomials of the second kind `Polynomial.Chebyshev.S`. -/
theorem coe_zpow_eq_chebyshevS_fin_two (A : SL(2, R)) (n : ℤ) :
    ((A ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (Chebyshev.S R (n - 1)).eval (A : Matrix (Fin 2) (Fin 2) R).trace •
          (A : Matrix (Fin 2) (Fin 2) R) -
        (Chebyshev.S R (n - 2)).eval (A : Matrix (Fin 2) (Fin 2) R).trace • 1 := by
  have hrec := coe_zpow_add_one_add_coe_zpow_sub_one_fin_two A
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two n h₁ h₀ =>
    -- `A ^ (n + 2) = tr A • A ^ (n + 1) - A ^ n`, and `S` obeys the same recurrence.
    have h := hrec (n + 1)
    rw [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at h
    rw [show (n : ℤ) + 1 - 1 = n by ring, show (n : ℤ) + 1 - 2 = n - 1 by ring] at h₁
    rw [show (n : ℤ) + 2 - 1 = n + 1 by ring, show (n : ℤ) + 2 - 2 = n by ring]
    have e := congrArg (eval (A : Matrix (Fin 2) (Fin 2) R).trace) (Chebyshev.S_add_one R n)
    have e' := congrArg (eval (A : Matrix (Fin 2) (Fin 2) R).trace) (Chebyshev.S_eq R n)
    simp only [eval_sub, eval_mul, eval_X] at e e'
    linear_combination (norm := module) h + (A : Matrix (Fin 2) (Fin 2) R).trace • h₁ - h₀ -
      e • (A : Matrix (Fin 2) (Fin 2) R) + e' • (1 : Matrix (Fin 2) (Fin 2) R)
  | neg_add_one n h₀ h₁ =>
    -- `A ^ (-n - 1) = tr A • A ^ (-n) - A ^ (-n + 1)`, and `S` obeys the same recurrence.
    have h := hrec (-n)
    rw [show -(n : ℤ) + 1 - 1 = -n by ring, show -(n : ℤ) + 1 - 2 = -n - 1 by ring] at h₁
    rw [show -(n : ℤ) - 1 - 1 = -n - 2 by ring, show -(n : ℤ) - 1 - 2 = -n - 3 by ring]
    have e := congrArg (eval (A : Matrix (Fin 2) (Fin 2) R).trace) (Chebyshev.S_sub_two R (-n))
    have e' := congrArg (eval (A : Matrix (Fin 2) (Fin 2) R).trace)
      (Chebyshev.S_sub_two R (-n - 1))
    rw [show -(n : ℤ) - 1 - 2 = -n - 3 by ring, show -(n : ℤ) - 1 - 1 = -n - 2 by ring] at e'
    simp only [eval_sub, eval_mul, eval_X] at e e'
    linear_combination (norm := module) h - h₁ + (A : Matrix (Fin 2) (Fin 2) R).trace • h₀ -
      e • (A : Matrix (Fin 2) (Fin 2) R) + e' • (1 : Matrix (Fin 2) (Fin 2) R)

/-- If `w ∈ SL(2, R)` satisfies `w A - B w = q • (A - B)`, then for every `n : ℤ`,
`w ^ n A - B w ^ n = (S_{n - 1}(tr w) q - S_{n - 2}(tr w)) • (A - B)`, with Mathlib's rescaled
Chebyshev polynomials of the second kind `Polynomial.Chebyshev.S`. -/
theorem coe_zpow_mul_sub_mul_eq_smul_fin_two (w : SL(2, R)) {A B : Matrix (Fin 2) (Fin 2) R}
    {q : R} (h : (w : Matrix (Fin 2) (Fin 2) R) * A - B * w = q • (A - B)) (n : ℤ) :
    ((w ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * A -
        B * ((w ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      ((Chebyshev.S R (n - 1)).eval (w : Matrix (Fin 2) (Fin 2) R).trace * q -
          (Chebyshev.S R (n - 2)).eval (w : Matrix (Fin 2) (Fin 2) R).trace) • (A - B) := by
  rw [coe_zpow_eq_chebyshevS_fin_two]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  linear_combination (norm := module)
    (Chebyshev.S R (n - 1)).eval (w : Matrix (Fin 2) (Fin 2) R).trace • h

/-- The trace of the `n`-th power of `A ∈ SL(2, R)` is `C_n(tr A)`, for every `n : ℤ`, with
Mathlib's rescaled Chebyshev polynomials of the first kind `Polynomial.Chebyshev.C`. -/
theorem trace_zpow_eq_chebyshevC_fin_two (A : SL(2, R)) (n : ℤ) :
    ((A ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (Chebyshev.C R n).eval (A : Matrix (Fin 2) (Fin 2) R).trace := by
  -- `tr (A ^ n) = x S_{n - 1}(x) - 2 S_{n - 2}(x)` with `x = tr A`, and
  -- `C_n = 2 S_n - X S_{n - 1} = X S_{n - 1} - 2 S_{n - 2}`.
  rw [coe_zpow_eq_chebyshevS_fin_two, trace_sub, trace_smul, trace_smul, trace_one,
    Chebyshev.C_eq_S_sub_X_mul_S, Chebyshev.S_eq R n]
  simp only [eval_sub, eval_mul, eval_X, eval_ofNat, Fintype.card_fin, smul_eq_mul,
    Nat.cast_ofNat]
  ring

/-- When `2` is invertible in `R`, the trace of the `n`-th power of `A ∈ SL(2, R)` is
`2 T_n(tr A / 2)`, with Mathlib's Chebyshev polynomials of the first kind
`Polynomial.Chebyshev.T`. -/
theorem trace_zpow_eq_two_mul_chebyshevT_fin_two [Invertible (2 : R)] (A : SL(2, R)) (n : ℤ) :
    ((A ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      2 * (Chebyshev.T R n).eval (⅟2 * (A : Matrix (Fin 2) (Fin 2) R).trace) := by
  rw [trace_zpow_eq_chebyshevC_fin_two, Chebyshev.C_eq_two_mul_T_comp_half_mul_X]
  simp [eval_comp]

end Matrix.SpecialLinearGroup
