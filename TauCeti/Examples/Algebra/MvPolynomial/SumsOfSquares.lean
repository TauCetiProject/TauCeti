/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.AffineMap
import TauCeti.Algebra.MvPolynomial.Motzkin
import TauCeti.Algebra.MvPolynomial.NewtonPolytope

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
* Two squares do not suffice in two variables: over an ordered field `R` such as `ℝ`, `x² + y² + 1`
  is a sum of three squares and not of two
  (`TauCeti.Examples.SumsOfSquares.X_sq_add_X_sq_add_one_ne_sq_add_sq`). If
  `x² + y² + 1 = a² + b²`, Reznick's theorem makes `a` and `b` affine; the coefficients of `1, x, y`
  in `a` and `b` then form three orthonormal vectors `(a_i, b_i)` of `R²`, and the determinant of
  their Gram matrix, the identity matrix, would be `0`.
* The Motzkin polynomial `M` vanishes at `(1, 1)`, and `(x² + y²)² M` is a sum of four squares
  although `M` is not.

## References

* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §3a, §4a and §5b.
-/

open MvPolynomial Finsupp

public section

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
    fin_cases i <;> fin_cases j <;> rfl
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
      fin_cases i <;> fin_cases j <;> rfl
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

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `x² + y² + 1` is a sum of three squares. -/
example : IsSumSq (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) R) := by
  simpa [sq] using ((IsSumSq.mul_self (X 0)).add (.mul_self (X 1))).add (.mul_self 1)

/-- If `x² + y² + 1 = ∑ᵢ qᵢ²`, every `qᵢ` has total degree at most `1`: twice each of its
exponents lies in the Newton polytope of `x² + y² + 1`, the triangle with vertices `(0, 0)`,
`(2, 0)` and `(0, 2)`. -/
private theorem totalDegree_le_one_of_eq_sum_sq {ι : Type*} {s : Finset ι}
    {q : ι → MvPolynomial (Fin 2) R}
    (h : (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) R) = ∑ i ∈ s, q i ^ 2) {k : ι}
    (hk : k ∈ s) : (q k).totalDegree ≤ 1 := by
  classical
  set S : Set (Fin 2 → ℝ) := {v | v 0 + v 1 ≤ 2}
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  have hN : newtonPolytope (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) R) ⊆ S := by
    refine (newtonPolytope_subset_iff hS).2 fun β hβ ↦ ?_
    rw [MvPolynomial.mem_support_iff] at hβ
    by_cases h₀ : single 0 2 = β
    · subst h₀; simp [S]
    by_cases h₁ : single 1 2 = β
    · subst h₁; simp [S]
    by_cases h₂ : 0 = β
    · subst h₂; simp [S]
    simp [coeff_X_pow, coeff_one, h₀, h₁, h₂] at hβ
  refine Finset.sup_le fun α hα ↦ ?_
  have h2α := hN (h ▸ two_smul_exponentVector_mem_newtonPolytope s q hk hα)
  simp only [S, Set.mem_ofPred_eq, Pi.smul_apply, exponentVector_apply, smul_eq_mul] at h2α
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
  exact_mod_cast (by linarith : (α 0 : ℝ) + α 1 ≤ 1)

/-- **Two squares do not suffice in two variables**: `x² + y² + 1` is not a sum of two squares of
polynomials over an ordered field, such as `ℝ`. -/
theorem X_sq_add_X_sq_add_one_ne_sq_add_sq (a b : MvPolynomial (Fin 2) R) :
    X 0 ^ 2 + X 1 ^ 2 + 1 ≠ a ^ 2 + b ^ 2 := by
  intro hab
  have hsum : (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) R) = ∑ i, ![a, b] i ^ 2 := by
    simp [Fin.sum_univ_two, hab]
  -- `a` and `b` are the polynomials of affine functionals `ℓ` and `m` on `R²`.
  obtain ⟨ℓ, rfl⟩ := AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one
    (totalDegree_le_one_of_eq_sum_sq hsum (Finset.mem_univ 0))
  obtain ⟨m, rfl⟩ := AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one
    (totalDegree_le_one_of_eq_sum_sq hsum (Finset.mem_univ 1))
  set a₀ := ℓ 0
  set a₁ := ℓ.linear (Pi.single 0 1)
  set a₂ := ℓ.linear (Pi.single 1 1)
  set b₀ := m 0
  set b₁ := m.linear (Pi.single 0 1)
  set b₂ := m.linear (Pi.single 1 1)
  have hev (x y : R) :
      x ^ 2 + y ^ 2 + 1 = (a₁ * x + a₂ * y + a₀) ^ 2 + (b₁ * x + b₂ * y + b₀) ^ 2 := by
    have := congrArg (eval ![x, y]) hab
    simpa [AffineMap.toMvPolynomial_eq_sum, Fin.sum_univ_two] using this
  -- The values at `(0, 0)`, `(±1, 0)`, `(0, ±1)` and `(1, 1)` show that the Gram matrix of the
  -- three vectors `(aᵢ, bᵢ)` of `R²` is the identity matrix.
  have h₀₀ := hev 0 0
  have h₁₀ := hev 1 0
  have h₁₀' := hev (-1) 0
  have h₀₁ := hev 0 1
  have h₀₁' := hev 0 (-1)
  have h₁₁ := hev 1 1
  have g₀₀ : a₀ ^ 2 + b₀ ^ 2 = 1 := by linear_combination -h₀₀
  have g₁₁ : a₁ ^ 2 + b₁ ^ 2 = 1 := by linear_combination (-(1 : R) / 2) * (h₁₀ + h₁₀') + h₀₀
  have g₂₂ : a₂ ^ 2 + b₂ ^ 2 = 1 := by linear_combination (-(1 : R) / 2) * (h₀₁ + h₀₁') + h₀₀
  have g₀₁ : a₀ * a₁ + b₀ * b₁ = 0 := by linear_combination (-(1 : R) / 4) * (h₁₀ - h₁₀')
  have g₀₂ : a₀ * a₂ + b₀ * b₂ = 0 := by linear_combination (-(1 : R) / 4) * (h₀₁ - h₀₁')
  have g₁₂ : a₁ * a₂ + b₁ * b₂ = 0 := by
    linear_combination (-(1 : R) / 2) * h₁₁ - g₀₀ / 2 - g₁₁ / 2 - g₂₂ / 2 - g₀₁ - g₀₂
  -- The Gram matrix of three vectors of `R²` has determinant `0`.
  have hdet : ∀ e₀₀ e₁₁ e₂₂ e₀₁ e₀₂ e₁₂ : R, a₀ ^ 2 + b₀ ^ 2 = e₀₀ → a₁ ^ 2 + b₁ ^ 2 = e₁₁ →
      a₂ ^ 2 + b₂ ^ 2 = e₂₂ → a₀ * a₁ + b₀ * b₁ = e₀₁ → a₀ * a₂ + b₀ * b₂ = e₀₂ →
      a₁ * a₂ + b₁ * b₂ = e₁₂ →
      e₀₀ * (e₁₁ * e₂₂ - e₁₂ ^ 2) - e₀₁ * (e₀₁ * e₂₂ - e₁₂ * e₀₂) +
        e₀₂ * (e₀₁ * e₁₂ - e₁₁ * e₀₂) = 0 := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    ring
  have := hdet 1 1 1 0 0 0 g₀₀ g₁₁ g₂₂ g₀₁ g₀₂ g₁₂
  norm_num at this

end OrderedField

/-! ### The Motzkin polynomial -/

/-- The Motzkin polynomial vanishes at `(1, 1)`, so its minimum on `ℝ²` is `0`. -/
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

/-- `(x² + y²)² M` is the sum of the squares of `x² − y²`, `p`, `xp` and `yp`, where
`p = x³y + xy³ − 2xy`. -/
example : (X 0 ^ 2 + X 1 ^ 2) ^ 2 * motzkin R =
    (X 0 ^ 2 - X 1 ^ 2) ^ 2 + (X 0 ^ 3 * X 1 + X 0 * X 1 ^ 3 - 2 * X 0 * X 1) ^ 2 +
      (X 0 * (X 0 ^ 3 * X 1 + X 0 * X 1 ^ 3 - 2 * X 0 * X 1)) ^ 2 +
      (X 1 * (X 0 ^ 3 * X 1 + X 0 * X 1 ^ 3 - 2 * X 0 * X 1)) ^ 2 := by
  rw [motzkin_def]
  ring

/-- `(x² + y²)² M` is a sum of squares, while the Motzkin polynomial `M` is not. -/
example : IsSumSq ((X 0 ^ 2 + X 1 ^ 2) ^ 2 * motzkin ℝ) ∧ ¬ IsSumSq (motzkin ℝ) := by
  refine ⟨?_, not_isSumSq_motzkin⟩
  have h : (X 0 ^ 2 + X 1 ^ 2) ^ 2 * motzkin ℝ =
      (X 0 ^ 2 - X 1 ^ 2) * (X 0 ^ 2 - X 1 ^ 2) +
        (X 0 ^ 3 * X 1 + X 0 * X 1 ^ 3 - 2 * X 0 * X 1) *
          (X 0 ^ 3 * X 1 + X 0 * X 1 ^ 3 - 2 * X 0 * X 1) +
        (X 0 ^ 4 * X 1 + X 0 ^ 2 * X 1 ^ 3 - 2 * X 0 ^ 2 * X 1) *
          (X 0 ^ 4 * X 1 + X 0 ^ 2 * X 1 ^ 3 - 2 * X 0 ^ 2 * X 1) +
        (X 0 ^ 3 * X 1 ^ 2 + X 0 * X 1 ^ 4 - 2 * X 0 * X 1 ^ 2) *
          (X 0 ^ 3 * X 1 ^ 2 + X 0 * X 1 ^ 4 - 2 * X 0 * X 1 ^ 2) := by
    rw [motzkin_def]
    ring
  rw [h]
  exact (((IsSumSq.mul_self _).add (.mul_self _)).add (.mul_self _)).add (.mul_self _)

/-! ### Binary forms -/

/-- `x⁶ + y⁶ = (x³)² + (y³)² = (x³ − 2xy²)² + (2x²y − y³)²`: a binary form with two
representations as a sum of two squares. -/
example : (X 0 ^ 6 + X 1 ^ 6 : MvPolynomial (Fin 2) R) = (X 0 ^ 3) ^ 2 + (X 1 ^ 3) ^ 2 ∧
    (X 0 ^ 6 + X 1 ^ 6 : MvPolynomial (Fin 2) R) =
      (X 0 ^ 3 - 2 * X 0 * X 1 ^ 2) ^ 2 + (2 * X 0 ^ 2 * X 1 - X 1 ^ 3) ^ 2 := by
  constructor <;> ring

end TauCeti.Examples.SumsOfSquares
