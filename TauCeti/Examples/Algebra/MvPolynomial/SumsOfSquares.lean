/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.MvPolynomial.ChoiLam
import TauCeti.Algebra.MvPolynomial.Motzkin
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.MvPolynomial.Robinson
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Basic
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Number
import TauCeti.Algebra.Ring.Semireal

/-!
# Checks for sums of squares of real polynomials

Small computations with sums of squares of real polynomials: Gram matrices in the sense of the
Gram matrix criterion (`MvPolynomial.exists_sum_sq_iff_exists_posSemidef`), Reznick's theorem on
the Newton polytope of a sum of squares (`MvPolynomial.two_smul_exponentVector_mem_newtonPolytope`),
the bound on the number of squares (`IsSumSq.exists_eq_sum_sq_choose`), the nonnegative forms that
are not sums of squares (`TauCeti.motzkin`, `TauCeti.choiLamS`, `TauCeti.robinson`,
`TauCeti.choiLamQ`), and Pólya's certificates for even positive definite forms
(`MvPolynomial.IsHomogeneous.eventually_isSumSq_sum_X_pow_pow_mul_expand`).

* A Gram matrix of a polynomial need not be unique: on the exponents `1, x, x²`, the polynomial
  `x⁴ + 1` has the Gram matrices with rows `(1, 0, c)`, `(0, −2c, 0)`, `(c, 0, 1)` for every real
  `c`, and exactly those with `−1 ≤ c ≤ 0` are positive semidefinite.
* Twice an exponent of a summand of a sum of squares lies in the Newton polytope of the sum, but
  need not be an exponent of the sum: `x⁴ + 1 = (x² − 1)² + (√2 x)²`, and `x²` has coefficient `0`
  in `x⁴ + 1`.
* Two squares do not suffice in two variables: over `ℝ`, `x² + y² + 1` is a sum of three squares
  and not of two (`MvPolynomial.X_sq_add_X_sq_add_one_ne_sq_add_sq`).
* The nonnegative quadratic polynomial `x² − 2xy + 2y² − 2y + 1 = (x − y)² + (y − 1)²` has a Gram
  matrix on `1, x, y` with eigenvalues `0`, `1` and `3`. The Motzkin polynomial, nonnegative of
  degree `6` and not a sum of squares, shows that the bound `2` on the degree matters.
* The Motzkin polynomial `M` vanishes at `(1, 1)`, and `(x² + y²)² M` is a sum of four squares
  although `M` is not.
* The Choi–Lam form `S` vanishes at `(1, 1, 1)`, and the anticyclic form
  `x⁴z² + z⁴y² + y⁴x² − 3x²y²z²` is `S(x, z, y)`, so it is not a sum of squares either.
* Robinson's form vanishes at ten points, at which the values of the ten cubic monomials form a
  matrix of determinant `128` (up to a sign depending on the orders of the points and monomials).
  This nonsingularity is what forces a cubic form vanishing at the ten points to be `0`.
* The pairs `(n, d)` for which Hilbert's theorem gives a nonnegative form of degree `2d` in `n`
  variables that is not a sum of squares are those outside his positive cases `n ≤ 2`, `d ≤ 1` and
  `(n, d) = (3, 2)`.
* `(x² + y²) (x⁴ − x²y² + y⁴) = x⁶ + y⁶` is a Pólya certificate for the even positive definite form
  `x⁴ − x²y² + y⁴`. No `(x² + y²)^N (x² − 2y²)` is a sum of squares. The even nonnegative Motzkin
  form `f(x², y², z²)` does not satisfy the hypothesis of Pólya's theorem: `f` vanishes at the point
  `(1/3, 1/3, 1/3)` of the simplex, so no `(u + v + w)^N f` has all its coefficients of degree
  `N + 3` positive.

## References

* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §2, §3a, §4a–§4c, §5b and §6.
* M. D. Choi and T. Y. Lam, *Extremal positive semidefinite forms*, Math. Ann. 231 (1977), 1–18.
* R. M. Robinson, *Some definite polynomials which are not sums of squares of real polynomials*,
  in *Selected questions of algebra and logic*, Nauka, Novosibirsk, 1973, 264–282.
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

/-! ### The number of squares -/

/-- In one variable, a sum of squares of degree at most `4` is a sum of `C(3, 2) = 3` squares of
polynomials of degree at most `2`. The bound is not sharp there: a nonnegative polynomial in one
variable is a sum of two squares (`Polynomial.exists_eq_sq_add_sq_of_nonneg`). -/
example {f : MvPolynomial (Fin 1) ℝ} (hf : IsSumSq f) (hd : f.totalDegree ≤ 4) :
    ∃ q : Fin 3 → MvPolynomial (Fin 1) ℝ, (∀ i, (q i).totalDegree ≤ 2) ∧ f = ∑ i, q i ^ 2 := by
  have h := hf.exists_eq_sum_sq_choose (d := 2) hd
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h

/-- `0` is the sum of `C(n + d, d)` copies of `0²`. -/
example (n d : ℕ) :
    (0 : MvPolynomial (Fin n) ℝ) =
      ∑ _i : Fin ((n + d).choose d), (0 : MvPolynomial (Fin n) ℝ) ^ 2 := by
  simp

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

/-! ### Polynomials of degree at most two -/

/-- `x² − 2xy + 2y² − 2y + 1 = (x − y)² + (y − 1)²`. -/
example : (X 0 ^ 2 - 2 * X 0 * X 1 + 2 * X 1 ^ 2 - 2 * X 1 + 1 : MvPolynomial (Fin 2) ℝ) =
    (X 0 - X 1) ^ 2 + (X 1 - 1) ^ 2 := by
  ring

/-- `x² − 2xy + 2y² − 2y + 1` has the Gram matrix `[[1, 0, −1], [0, 1, −1], [−1, −1, 2]]` on the
exponents of `1`, `x` and `y`. -/
example : (X 0 ^ 2 - 2 * X 0 * X 1 + 2 * X 1 ^ 2 - 2 * X 1 + 1 : MvPolynomial (Fin 2) ℝ) =
    ∑ i : Fin 3, ∑ j : Fin 3,
      monomial (![0, single 0 1, single 1 1] i + ![0, single 0 1, single 1 1] j)
        (!![1, 0, -1; 0, 1, -1; -1, -1, 2] i j) := by
  simp [Fin.sum_univ_three, monomial_add_single, ← C_mul_X_pow_eq_monomial, map_ofNat C 2]
  ring

/-- The Gram matrix `[[1, 0, −1], [0, 1, −1], [−1, −1, 2]]` has the eigenvalues `0`, `1` and `3`:
its characteristic polynomial is `X (X − 1) (X − 3)`. -/
example : (!![1, 0, -1; 0, 1, -1; -1, -1, 2] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
    Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 3) := by
  simp [Matrix.charpoly, Matrix.det_fin_three, map_ofNat Polynomial.C 2]
  ring

/-- The Gram matrix `[[1, 0, −1], [0, 1, −1], [−1, −1, 2]]` is positive semidefinite. -/
example : (!![1, 0, -1; 0, 1, -1; -1, -1, 2] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]

/-- The bound on the degree matters: the Motzkin polynomial is nonnegative, of degree `6`, and not a
sum of squares. -/
example : (motzkin ℝ).totalDegree = 6 ∧ (∀ x, 0 ≤ eval x (motzkin ℝ)) ∧
    ¬ IsSumSq (motzkin ℝ) := by
  refine ⟨le_antisymm ?_ ?_, fun x ↦ ?_, not_isSumSq_motzkin⟩
  · refine Finset.sup_le fun m hm ↦ ?_
    have := support_motzkin_subset ℝ hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> simp [sum_add_index']
  · have h : single 0 4 + single 1 2 ∈ (motzkin ℝ).support := by
      rw [MvPolynomial.mem_support_iff, motzkin_eq_monomial_add]
      simp [coeff_monomial, coeff_one, Finsupp.ext_iff, Fin.forall_fin_two]
    simpa [sum_add_index'] using le_totalDegree h
  · convert eval_motzkinForm_nonneg ![x 0, x 1, 1] using 1
    simp [eval_motzkin, eval_motzkinForm]
    ring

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

/-! ### The Choi–Lam form -/

/-- The Choi–Lam form `S` vanishes at `(1, 1, 1)`, and `S(1, 2, 0) = 4`. -/
example : eval ![1, 1, 1] (choiLamS ℝ) = 0 ∧ eval ![1, 2, 0] (choiLamS ℝ) = 4 := by
  norm_num [eval_choiLamS]

/-- The anticyclic form `x⁴z² + z⁴y² + y⁴x² − 3x²y²z²` is `S(x, z, y)`, so it is not a sum of
squares either. -/
example : rename (Equiv.swap (1 : Fin 3) 2) (choiLamS ℝ) =
      X 0 ^ 4 * X 2 ^ 2 + X 2 ^ 4 * X 1 ^ 2 + X 1 ^ 4 * X 0 ^ 2 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 ∧
    ¬ IsSumSq (X 0 ^ 4 * X 2 ^ 2 + X 2 ^ 4 * X 1 ^ 2 + X 1 ^ 4 * X 0 ^ 2 -
      3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ) := by
  have h : rename (Equiv.swap (1 : Fin 3) 2) (choiLamS ℝ) =
      X 0 ^ 4 * X 2 ^ 2 + X 2 ^ 4 * X 1 ^ 2 + X 1 ^ 4 * X 0 ^ 2 -
        3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := by
    simp [choiLamS_def, Equiv.swap_apply_of_ne_of_ne, map_ofNat (rename _) 3]
    ring
  refine ⟨h, ?_⟩
  rw [← h, isSumSq_rename_iff (Equiv.injective _)]
  exact not_isSumSq_choiLamS

/-! ### Robinson's form -/

/-- Robinson's form vanishes at `(1, 1, 1)` and at `(1, 1, 0)`. -/
example : eval ![1, 1, 1] (robinson ℝ) = 0 ∧ eval ![1, 1, 0] (robinson ℝ) = 0 := by
  norm_num

/-- Robinson's form vanishes at the ten points `Z` listed below, and the values there of the ten
cubic monomials `x³`, `x²y`, `x²z`, `xy²`, `xyz`, `xz²`, `y³`, `y²z`, `yz²` and `z³` (exponents `E`)
form, in these orders, a matrix of determinant `128`. -/
example :
    let Z : Fin 10 → Fin 3 → ℤ := ![![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![1, 1, 1],
      ![1, 1, -1], ![0, 1, 1], ![0, 1, -1], ![1, -1, 1], ![1, -1, -1]]
    let E : Fin 10 → Fin 3 → ℕ := ![![3, 0, 0], ![2, 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 1, 1],
      ![1, 0, 2], ![0, 3, 0], ![0, 2, 1], ![0, 1, 2], ![0, 0, 3]]
    (∀ i, eval (fun k ↦ (Z i k : ℝ)) (robinson ℝ) = 0) ∧
      (Matrix.of fun i j ↦ ∏ k, Z i k ^ E j k).det = 128 := by
  intro Z E
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [Z], ?_⟩
  -- The matrix is `L * U` for a lower triangular `L` with diagonal
  -- `(1, −2, 1, −2, 1, 2, 1, −2, −2, 4)` and an upper unitriangular `U`.
  let L : Fin 10 → Fin 10 → ℤ :=
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, -2, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      ![1, -1, -1, -2, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
      ![1, 0, -1, -1, -1, 2, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, -2, 0, 0],
      ![1, -2, 1, 1, -1, 2, 0, 2, -2, 0],
      ![1, -2, -1, -1, 1, 0, 0, -2, -2, 4]]
  let U : Fin 10 → Fin 10 → ℤ :=
    ![![1, 1, 0, 1, 0, 0, 1, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 1, -1, 0, 1, 0, 0, 0, 1],
      ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 1, 0, 1, 1, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  have hLU : (Matrix.of fun i j ↦ ∏ k, Z i k ^ E j k) = Matrix.of L * Matrix.of U := by
    decide
  have hL : (Matrix.of L).IsLowerTriangular := by
    intro i j hij
    exact (by decide : ∀ i j : Fin 10, i < j → L i j = 0) i j hij
  have hU : (Matrix.of U).IsUpperTriangular := by
    intro i j hij
    exact (by decide : ∀ i j : Fin 10, j < i → U i j = 0) i j hij
  rw [hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL,
    Matrix.det_of_isUpperTriangular hU]
  decide

/-! ### Hilbert's theorem -/

/-- `x² M₃ = x⁶y² + x⁴y⁴ + x²z⁶ − 3x⁴y²z²` for the Motzkin form `M₃`, a form of degree `8`. -/
example : X 0 ^ 2 * motzkinForm ℝ =
      X 0 ^ 6 * X 1 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 0 ^ 2 * X 2 ^ 6 - 3 * X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 ∧
    (X 0 ^ 2 * motzkinForm ℝ).IsHomogeneous 8 :=
  ⟨by rw [motzkinForm_def]; ring, (isHomogeneous_X_pow 0 2).mul (isHomogeneous_motzkinForm ℝ)⟩

/-- The Choi–Lam quartic `Q` vanishes at `(1, 1, 1, 1)`. -/
example : eval 1 (choiLamQ ℝ) = 0 := by
  norm_num [eval_choiLamQ]

/-- The pairs `(n, d)` left out by the negative half of Hilbert's theorem are those of its
positive half: `n ≤ 2`, `d ≤ 1`, and ternary quartics. -/
example (n d : ℕ) : ¬ ((3 ≤ n ∧ 3 ≤ d) ∨ (4 ≤ n ∧ 2 ≤ d)) ↔ n ≤ 2 ∨ d ≤ 1 ∨ (n = 3 ∧ d = 2) := by
  omega

/-! ### Even positive definite forms -/

/-- `x⁴ − x²y² + y⁴` is `f(x², y²)` for `f = u² − uv + v²`; it is `(x² − y²)² + x²y²`, and
`(x² + y²) (x⁴ − x²y² + y⁴) = x⁶ + y⁶` and `(x² + y²)² (x⁴ − x²y² + y⁴) = x⁸ + x⁶y² + x²y⁶ + y⁸`
are sums of squares of monomials. -/
example : expand 2 (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
      X 0 ^ 4 - X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 ∧
    (X 0 ^ 4 - X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 : MvPolynomial (Fin 2) ℝ) =
      (X 0 ^ 2 - X 1 ^ 2) ^ 2 + (X 0 * X 1) ^ 2 ∧
    (X 0 ^ 2 + X 1 ^ 2) * (X 0 ^ 4 - X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 : MvPolynomial (Fin 2) ℝ) =
      (X 0 ^ 3) ^ 2 + (X 1 ^ 3) ^ 2 ∧
    (X 0 ^ 2 + X 1 ^ 2) ^ 2 * (X 0 ^ 4 - X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 : MvPolynomial (Fin 2) ℝ) =
      (X 0 ^ 4) ^ 2 + (X 0 ^ 3 * X 1) ^ 2 + (X 0 * X 1 ^ 3) ^ 2 + (X 1 ^ 4) ^ 2 := by
  refine ⟨?_, by ring, by ring, by ring⟩
  simp
  ring

/-- `x² − 2y² = f(x², y²)` for `f = u − 2v` is negative at `(0, 1)`, and so is every
`(x² + y²)^N (x² − 2y²)`, which is therefore not a sum of squares. -/
example (N : ℕ) :
    eval ![0, 1] ((X 0 ^ 2 + X 1 ^ 2) ^ N * expand 2 (X 0 - 2 * X 1 : MvPolynomial (Fin 2) ℝ)) < 0 ∧
    ¬ IsSumSq ((X 0 ^ 2 + X 1 ^ 2) ^ N * expand 2 (X 0 - 2 * X 1 : MvPolynomial (Fin 2) ℝ)) := by
  have h : eval ![0, 1]
      ((X 0 ^ 2 + X 1 ^ 2) ^ N * expand 2 (X 0 - 2 * X 1 : MvPolynomial (Fin 2) ℝ)) = -2 := by
    simp [map_ofNat (expand 2) 2]
  refine ⟨by rw [h]; norm_num, fun hs ↦ ?_⟩
  have := (hs.map (eval ![0, 1])).nonneg
  rw [h] at this
  norm_num at this

/-- The Motzkin form `M₃` is `f(x², y², z²)` for `f = u²v + uv² − 3uvw + w³`, which vanishes at
`(1, 1, 1)`, a positive multiple of the point `(1/3, 1/3, 1/3)` of the simplex. So no
`(u + v + w)^N f` has all its coefficients of degree `N + 3` positive: their sum is the value
`3^N f(1, 1, 1) = 0`. -/
example (N : ℕ) :
    expand 2 (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 - 3 * X 0 * X 1 * X 2 + X 2 ^ 3 :
      MvPolynomial (Fin 3) ℝ) = motzkinForm ℝ ∧
    ¬ ∀ β : Fin 3 →₀ ℕ, β.degree = N + 3 → 0 < ((∑ i, X i) ^ N *
      (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 - 3 * X 0 * X 1 * X 2 + X 2 ^ 3 :
        MvPolynomial (Fin 3) ℝ)).coeff β := by
  set f : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 - 3 * X 0 * X 1 * X 2 + X 2 ^ 3
  refine ⟨by simp [f, motzkinForm_def, map_ofNat (expand 2) 3]; ring, fun hpos ↦ ?_⟩
  have hf : f.IsHomogeneous 3 := by
    have h : (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 - C 3 * (X 0 * X 1 * X 2) + X 2 ^ 3 :
        MvPolynomial (Fin 3) ℝ).IsHomogeneous 3 :=
      ((((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X ℝ 1)).add
        ((isHomogeneous_X ℝ 0).mul (isHomogeneous_X_pow 1 2))).sub
        ((((isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 1)).mul (isHomogeneous_X ℝ 2)).C_mul 3)).add
        (isHomogeneous_X_pow 2 3)
    convert h using 2
    simp only [map_ofNat]
    ring
  set g := (∑ i, X i : MvPolynomial (Fin 3) ℝ) ^ N * f
  have hg : g.IsHomogeneous (N + 3) := by
    simpa using ((IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_X ℝ i).pow N).mul hf
  -- The value of `g` at `(1, 1, 1)` is the sum of its coefficients, all of degree `N + 3`.
  have h0 : eval 1 g = 0 := by
    simp [g, f]
    norm_num
  have hβ : (single 0 (N + 3) : Fin 3 →₀ ℕ) ∈ g.support :=
    MvPolynomial.mem_support_iff.2 (hpos _ (by simp)).ne'
  have h1 : 0 < eval 1 g := by
    rw [eval_eq]
    refine Finset.sum_pos (fun β hβ ↦ ?_) ⟨_, hβ⟩
    simpa using hpos β (by rw [degree_eq_weight_one]; exact hg (MvPolynomial.mem_support_iff.1 hβ))
  exact h1.ne' h0

end TauCeti.Examples.SumsOfSquares
