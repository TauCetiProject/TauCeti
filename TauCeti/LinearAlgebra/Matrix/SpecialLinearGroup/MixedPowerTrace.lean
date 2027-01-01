/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Chebyshev

/-!
# The trace polynomial of the mixed-power word `γ₁^m γ₂^n`

Let `A, B ∈ SL(2, R)` and `m, n ∈ ℤ`. Writing `x = tr A`, `y = tr B`, `z = tr (A B)`, the
Chebyshev power formula `A^m = S_{m-1}(x) A - S_{m-2}(x) 1` (and similarly for `B^n`) gives

`A^m B^n = S_{m-1}(x) S_{n-1}(y) A B - S_{m-1}(x) S_{n-2}(y) A
            - S_{m-2}(x) S_{n-1}(y) B + S_{m-2}(x) S_{n-2}(y) 1`.

Taking traces yields

`tr (A^m B^n) = S_{m-1}(x) S_{n-1}(y) z - S_{m-1}(x) S_{n-2}(y) x
                - S_{m-2}(x) S_{n-1}(y) y + 2 S_{m-2}(x) S_{n-2}(y)`.

This is an explicit two-generator trace polynomial in the sense of
`SurfaceGroupCharacterVarieties` §0.5: the word `γ₁^m γ₂^n` of the free group on two generators is
sent to `mixedPowerTracePolynomial m n ∈ ℤ[x, y, z]`, and its evaluation at
`(tr A, tr B, tr (A B))` is the trace of `A^m B^n` over every commutative ring. It contains the
checks `P_{γ₁⁻¹γ₂} = x y - z` (`m = -1`, `n = 1`), `P_{γ₁²γ₂} = x z - y` (`m = 2`, `n = 1`)
and `P_{γ₁γ₂} = z` (`m = n = 1`), and the power cases (`m` or `n` zero) reduce to the Chebyshev
polynomials of the first kind.

## Main results

* `TauCeti.mixedPowerTracePolynomial`: the integer polynomial for `γ₁^m γ₂^n`, in variables
  `x = X 0`, `y = X 1`, `z = X 2`.
* `TauCeti.mixedPowerTracePolynomial_eval`: evaluating it at `(tr A, tr B, tr (A B))` gives
  `tr (A^m B^n)` over every commutative ring.
* `TauCeti.trace_zpow_mul_zpow_fin_two`: the same formula in expanded Chebyshev form.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped MatrixGroups

namespace TauCeti

variable {R : Type*} [CommRing R]

private lemma aeval_eval_map_X0 (p : Polynomial ℤ) (f : Fin 3 → R) :
    MvPolynomial.aeval f
        ((p.map (algebraMap ℤ (MvPolynomial (Fin 3) ℤ))).eval (MvPolynomial.X 0)) =
      (p.map (algebraMap ℤ R)).eval (f 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
      rw [Polynomial.map_add, Polynomial.eval_add]
  | monomial n c =>
      simp [Polynomial.eval_monomial, MvPolynomial.aeval_X]

private lemma aeval_eval_map_X1 (p : Polynomial ℤ) (f : Fin 3 → R) :
    MvPolynomial.aeval f
        ((p.map (algebraMap ℤ (MvPolynomial (Fin 3) ℤ))).eval (MvPolynomial.X 1)) =
      (p.map (algebraMap ℤ R)).eval (f 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
      rw [Polynomial.map_add, Polynomial.eval_add]
  | monomial n c =>
      simp [Polynomial.eval_monomial, MvPolynomial.aeval_X]

/-- The integer trace polynomial of the word `γ₁^m γ₂^n` in variables `x = X 0`, `y = X 1`,
`z = X 2`, where `x = tr A`, `y = tr B` and `z = tr (A B)` for `A, B ∈ SL(2, R)`. -/
noncomputable def mixedPowerTracePolynomial (m n : ℤ) : MvPolynomial (Fin 3) ℤ :=
  let x : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  (Chebyshev.S ℤ (m - 1)).aeval x * (Chebyshev.S ℤ (n - 1)).aeval y * z -
    (Chebyshev.S ℤ (m - 1)).aeval x * (Chebyshev.S ℤ (n - 2)).aeval y * x -
    (Chebyshev.S ℤ (m - 2)).aeval x * (Chebyshev.S ℤ (n - 1)).aeval y * y +
    2 * (Chebyshev.S ℤ (m - 2)).aeval x * (Chebyshev.S ℤ (n - 2)).aeval y

/-- **Mixed-power trace formula.** For `A, B ∈ SL(2, R)` and `m, n ∈ ℤ`,
`tr (A^m B^n) = S_{m-1}(tr A) S_{n-1}(tr B) tr (A B) - S_{m-1}(tr A) S_{n-2}(tr B) tr A
  - S_{m-2}(tr A) S_{n-1}(tr B) tr B + 2 S_{m-2}(tr A) S_{n-2}(tr B)`. -/
theorem trace_zpow_mul_zpow_fin_two (A B : SL(2, R)) (m n : ℤ) :
    (((A ^ m * B ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) =
      (Chebyshev.S R (m - 1)).eval (A : Matrix (Fin 2) (Fin 2) R).trace *
          (Chebyshev.S R (n - 1)).eval (B : Matrix (Fin 2) (Fin 2) R).trace *
            ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace -
        (Chebyshev.S R (m - 1)).eval (A : Matrix (Fin 2) (Fin 2) R).trace *
          (Chebyshev.S R (n - 2)).eval (B : Matrix (Fin 2) (Fin 2) R).trace *
            (A : Matrix (Fin 2) (Fin 2) R).trace -
        (Chebyshev.S R (m - 2)).eval (A : Matrix (Fin 2) (Fin 2) R).trace *
          (Chebyshev.S R (n - 1)).eval (B : Matrix (Fin 2) (Fin 2) R).trace *
            (B : Matrix (Fin 2) (Fin 2) R).trace +
        2 * (Chebyshev.S R (m - 2)).eval (A : Matrix (Fin 2) (Fin 2) R).trace *
          (Chebyshev.S R (n - 2)).eval (B : Matrix (Fin 2) (Fin 2) R).trace := by
  have hA := Matrix.SpecialLinearGroup.coe_zpow_eq_chebyshevS_fin_two A m
  have hB := Matrix.SpecialLinearGroup.coe_zpow_eq_chebyshevS_fin_two B n
  rw [Matrix.SpecialLinearGroup.coe_mul, hA, hB]
  set a : R := (Chebyshev.S R (m - 1)).eval (A : Matrix (Fin 2) (Fin 2) R).trace
  set b : R := (Chebyshev.S R (m - 2)).eval (A : Matrix (Fin 2) (Fin 2) R).trace
  set c : R := (Chebyshev.S R (n - 1)).eval (B : Matrix (Fin 2) (Fin 2) R).trace
  set d : R := (Chebyshev.S R (n - 2)).eval (B : Matrix (Fin 2) (Fin 2) R).trace
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Matrix.SpecialLinearGroup.coe_mul, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Evaluation of the mixed-power trace polynomial.** For `A, B ∈ SL(2, R)`, evaluating
`mixedPowerTracePolynomial m n` at `(tr A, tr B, tr (A B))` gives `tr (A^m B^n)`. -/
theorem mixedPowerTracePolynomial_eval (A B : SL(2, R)) (m n : ℤ) :
    MvPolynomial.aeval
        ![ (A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ]
        (mixedPowerTracePolynomial m n) =
      (((A ^ m * B ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) := by
  have hS0 (k : ℤ) :
      MvPolynomial.aeval
          ![ (A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
            ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ]
          ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ))
            (Chebyshev.S (R := ℤ) k)) =
        (Chebyshev.S R k).eval (A : Matrix (Fin 2) (Fin 2) R).trace := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    rw [aeval_eval_map_X0]
    rw [← Polynomial.Chebyshev.map_S (algebraMap ℤ R) k]
    rfl
  have hS1 (k : ℤ) :
      MvPolynomial.aeval
          ![ (A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
            ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ]
          ((Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ))
            (Chebyshev.S (R := ℤ) k)) =
        (Chebyshev.S R k).eval (B : Matrix (Fin 2) (Fin 2) R).trace := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    rw [aeval_eval_map_X1]
    rw [← Polynomial.Chebyshev.map_S (algebraMap ℤ R) k]
    rfl
  rw [trace_zpow_mul_zpow_fin_two A B m n]
  simp only [mixedPowerTracePolynomial, map_add, map_sub, map_mul, map_ofNat, hS0, hS1,
    MvPolynomial.aeval_X]
  rfl

end TauCeti
