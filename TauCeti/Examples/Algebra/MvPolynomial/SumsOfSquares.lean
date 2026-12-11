/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.MvPolynomial.Motzkin
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Basic
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Number

/-!
# Checks for sums of squares of real polynomials

Small computations with sums of squares of real polynomials: Gram matrices in the sense of the
Gram matrix criterion (`MvPolynomial.exists_sum_sq_iff_exists_posSemidef`), Reznick's theorem on
the Newton polytope of a sum of squares (`MvPolynomial.two_smul_exponentVector_mem_newtonPolytope`)
and the Motzkin polynomial (`TauCeti.motzkin`).

* A Gram matrix of a polynomial need not be unique: on the exponents `1, x, x²`, the polynomial
  `x⁴ + 1` has the Gram matrices with rows `(1, 0, c)`, `(0, −2c, 0)`, `(c, 0, 1)` for every real
  `c`, and exactly those with `−1 ≤ c ≤ 0` are positive semidefinite.
* Twice an exponent of a summand of a sum of squares lies in the Newton polytope of the sum, but
  need not be an exponent of the sum: `x⁴ + 1 = (x² − 1)² + (√2 x)²`, and `x²` has coefficient `0`
  in `x⁴ + 1`.
* Two squares do not suffice in two variables: over `ℝ`, `x² + y² + 1` is a sum of three squares
  and not of two (`MvPolynomial.X_sq_add_X_sq_add_one_ne_sq_add_sq`).
* The Motzkin polynomial `M` vanishes at `(1, 1)`, and `(x² + y²)² M` is a sum of four squares
  although `M` is not.

## References

* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §3a, §4a and §5b.
-/

open MvPolynomial Finsupp

namespace TauCeti.Examples.SumsOfSquares

/-! ### Gram matrices -/

/-- `x² + 2xy + 2y² = (x + y)² + y²`. -/
example : (X 0 ^ 2 + 2 * X 0 * X 1 + 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
    (X 0 + X 1) ^ 2 + X 1 ^ 2 := by
  ring

/-- `x² + 2xy + 2y²` has the Gram matrix `[[1, 1], [1, 2]]` on the exponents of `x` and `y`. -/
example : (X 0 ^ 2 + 2 * X 0 * X 1 + 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
    ∑ i : Fin 2, ∑ j : Fin 2, monomial (single i 1 + single j 1) (!![1, 1; 1, 2] i j) := by
  have h (i j : Fin 2) (r : ℝ) : monomial (single i 1 + single j 1) r = C r * X i * X j := by
    simp [X, C_mul_monomial, monomial_mul_monomial]
  simp only [Fin.sum_univ_two, h]
  simp [map_ofNat C 2]
  ring

/-- The Gram matrix `[[1, 1], [1, 2]]` is positive semidefinite. -/
example : (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial]
    simp
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]

/-- The Gram matrices `[[1, 0, c], [0, −2c, 0], [c, 0, 1]]` of `x⁴ + 1` on the exponents
`1, x, x²`. -/
example (c : ℝ) : (X 0 ^ 4 + 1 : MvPolynomial (Fin 1) ℝ) =
    ∑ i : Fin 3, ∑ j : Fin 3,
      monomial (single 0 (i + j : ℕ)) (!![1, 0, c; 0, -2 * c, 0; c, 0, 1] i j) := by
  simp only [Fin.sum_univ_three, ← C_mul_X_pow_eq_monomial]
  simp [map_ofNat C 2]
  ring

/-- The Gram matrix `[[1, 0, c], [0, −2c, 0], [c, 0, 1]]` of `x⁴ + 1` is positive semidefinite
exactly when `−1 ≤ c ≤ 0`. -/
example (c : ℝ) :
    (!![1, 0, c; 0, -2 * c, 0; c, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef ↔
      -1 ≤ c ∧ c ≤ 0 := by
  constructor
  · intro h
    have h₁ := h.dotProduct_mulVec_nonneg ![0, 1, 0]
    have h₂ := h.dotProduct_mulVec_nonneg ![1, 0, 1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨hc₁, hc₂⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0 + c * x 2), mul_nonneg (by nlinarith : 0 ≤ 1 - c ^ 2)
        (sq_nonneg (x 2)), mul_nonneg (by linarith : 0 ≤ -c) (sq_nonneg (x 1))]

/-- The Gram matrix with `c = −1` gives `x⁴ + 1 = (x² − 1)² + 2x²`. -/
example : (X 0 ^ 4 + 1 : MvPolynomial (Fin 1) ℝ) = (X 0 ^ 2 - 1) ^ 2 + 2 * X 0 ^ 2 := by
  ring

/-! ### Newton polytopes -/

/-- `(x + 1)² + (x − 1)² = 2x² + 2`: the cross terms cancel. -/
example : ((X 0 + 1) ^ 2 + (X 0 - 1) ^ 2 : MvPolynomial (Fin 1) ℝ) = 2 * X 0 ^ 2 + 2 := by
  ring

/-- Twice the exponent `1` of the summand `√2 x` of `x⁴ + 1 = (x² − 1)² + (√2 x)²` lies in the
Newton polytope of `x⁴ + 1`, although `x²` has coefficient `0` in `x⁴ + 1`. -/
example :
    (2 : ℝ) • exponentVector (single 0 1) ∈ newtonPolytope (X 0 ^ 4 + 1 : MvPolynomial (Fin 1) ℝ) ∧
    (X 0 ^ 4 + 1 : MvPolynomial (Fin 1) ℝ).coeff (single 0 2) = 0 := by
  classical
  refine ⟨?_, by simp [coeff_X_pow, coeff_one, (single_ne_zero.2 two_ne_zero).symm]⟩
  have h : (X 0 ^ 4 + 1 : MvPolynomial (Fin 1) ℝ) =
      ∑ i : Fin 2, ![X 0 ^ 2 - 1, C (√2) * X 0] i ^ 2 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← C_pow,
      Real.sq_sqrt zero_le_two, map_ofNat]
    ring
  rw [h]
  refine two_smul_exponentVector_mem_newtonPolytope Finset.univ _ (Finset.mem_univ 1) ?_
  simp [MvPolynomial.mem_support_iff]

/-! ### Sums of two squares -/

/-- In one variable, `x⁴ − 2x³ + 3x² − 2x + 1 = (x² − x + 1)² + 0²` and `x² + 1 = x² + 1²`. -/
example : (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 - 2 * Polynomial.X + 1 :
      Polynomial ℝ) = (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 2 + 0 ^ 2 ∧
    (Polynomial.X ^ 2 + 1 : Polynomial ℝ) = Polynomial.X ^ 2 + 1 ^ 2 := by
  constructor <;> ring

/-- `x² + y² + 1` is a sum of three squares. -/
example {R : Type*} [CommSemiring R] :
    IsSumSq (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) R) := by
  simpa [sq] using ((IsSumSq.mul_self (X 0)).add (.mul_self (X 1))).add (.mul_self 1)

/-- Two squares do not suffice in two variables: `x² + y² + 1` is not `a² + b²`. -/
example (a b : MvPolynomial (Fin 2) ℝ) : X 0 ^ 2 + X 1 ^ 2 + 1 ≠ a ^ 2 + b ^ 2 :=
  X_sq_add_X_sq_add_one_ne_sq_add_sq a b

/-! ### The Motzkin polynomial -/

/-- The Motzkin polynomial vanishes at `(1, 1)`. -/
example : eval ![1, 1] (motzkin ℝ) = 0 := by
  norm_num

/-- The exponents `α` of two variables with `α₁ ≤ 2α₀`, `α₀ ≤ 2α₁` and `α₀ + α₁ ≤ 3`, half the
Newton polytope of the Motzkin polynomial, are `(0, 0)`, `(1, 1)`, `(2, 1)` and `(1, 2)`. -/
example : {α : ℕ × ℕ | α.2 ≤ 2 * α.1 ∧ α.1 ≤ 2 * α.2 ∧ α.1 + α.2 ≤ 3} =
    {(0, 0), (1, 1), (2, 1), (1, 2)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

variable {R : Type*} [CommRing R]

/-- `(x² + y²)² M = (x³y + xy³ − 2xy)² (1 + x² + y²) + (x² − y²)²` for the Motzkin polynomial
`M`. -/
example : (X 0 ^ 2 + X 1 ^ 2) ^ 2 * motzkin R =
    (X 0 ^ 3 * X 1 + X 0 * X 1 ^ 3 - 2 * X 0 * X 1) ^ 2 * (1 + X 0 ^ 2 + X 1 ^ 2) +
      (X 0 ^ 2 - X 1 ^ 2) ^ 2 := by
  rw [motzkin_def]
  ring

/-- `(x² + y²)² M` is a sum of squares, namely of `x² − y²`, `p`, `xp` and `yp`, where
`p = x³y + xy³ − 2xy`, while the Motzkin polynomial `M` is not. -/
example : IsSumSq ((X 0 ^ 2 + X 1 ^ 2) ^ 2 * motzkin ℝ) ∧ ¬ IsSumSq (motzkin ℝ) := by
  refine ⟨?_, not_isSumSq_motzkin⟩
  have h : (X 0 ^ 2 + X 1 ^ 2) ^ 2 * motzkin ℝ =
      (X 0 ^ 2 - X 1 ^ 2) ^ 2 + (X 0 ^ 3 * X 1 + X 0 * X 1 ^ 3 - 2 * X 0 * X 1) ^ 2 +
        (X 0 * (X 0 ^ 3 * X 1 + X 0 * X 1 ^ 3 - 2 * X 0 * X 1)) ^ 2 +
        (X 1 * (X 0 ^ 3 * X 1 + X 0 * X 1 ^ 3 - 2 * X 0 * X 1)) ^ 2 := by
    rw [motzkin_def]
    ring
  rw [h]
  simpa only [sq] using
    (((IsSumSq.mul_self _).add (.mul_self _)).add (.mul_self _)).add (.mul_self _)

/-! ### Binary forms -/

/-- `x⁶ + y⁶ = (x³)² + (y³)² = (x³ − 2xy²)² + (2x²y − y³)²`: a binary form with two
representations as a sum of two squares. -/
example : (X 0 ^ 6 + X 1 ^ 6 : MvPolynomial (Fin 2) R) = (X 0 ^ 3) ^ 2 + (X 1 ^ 3) ^ 2 ∧
    (X 0 ^ 6 + X 1 ^ 6 : MvPolynomial (Fin 2) R) =
      (X 0 ^ 3 - 2 * X 0 * X 1 ^ 2) ^ 2 + (2 * X 0 ^ 2 * X 1 - X 1 ^ 3) ^ 2 := by
  constructor <;> ring

end TauCeti.Examples.SumsOfSquares
