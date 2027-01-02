/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Recurrence
public import TauCeti.Probability.Moments.PolynomialDensity
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.LinearAlgebra.Matrix.Hankel.Hamburger
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.PolynomialMemLp

/-!
# The moment sequence of a Jacobi matrix and its solutions

For real sequences `a b : ℕ → ℝ` with Jacobi expression `τ` and unit vector `e₀`, the moment
sequence of the Jacobi matrix is `sₙ = (τⁿ e₀)₀`, and its solutions are the probability measures
`μ` on `ℝ` with finite moments `∫ xⁿ dμ = sₙ`. This file shows that, when no `aₙ` vanishes, a
measure (with no integrability assumed) is a solution exactly when the polynomials of the first
kind `pₙ` are orthonormal in `L²(μ)`.

The argument is algebraic and is carried out for an arbitrary linear functional `L` on `ℝ[X]`,
specialised at the end to integration against `μ`, which is the Riesz functional of the moments
of `μ` (`TauCeti.OrthogonalPolynomials.integral_eval_eq_rieszFunctional_moment`). If `L` has the
moments `L(Xᵏ) = sₖ`, then `L(Xᵏ pₙ) = (τᵏ e₀)ₙ` for all `k` and `n`. Since `τᵏ e₀` vanishes
beyond the index `k`, the polynomial `pₙ` is orthogonal to the polynomials of lower degree. When
`a₀, …, aₖ₋₁` do not vanish, the `k`-th entry `a₀ ⋯ aₖ₋₁` of `τᵏ e₀` is the inverse of the
leading coefficient of `pₖ`, and we get `L(pₖ²) = 1`. Conversely, when no `aₙ` vanishes and
`L(pₙ) = δₙ₀`, the three-term relation of the first kind gives `L(Xᵏ pₙ) = (τᵏ e₀)ₙ` by induction
on `k`, whence the moments. For a measure, orthonormality of the `pₙ` in `L²(μ)` already forces
finite moments, by the same three-term relation.

A solution always exists, for all real sequences `a` and `b`: by the Green sum, `s_{j+k}` is the
inner product of `τʲ e₀` and `τᵏ e₀`, so the Hankel matrix of the moments is positive semidefinite,
and Hamburger's theorem applies.

## Main definitions

* `TauCeti.JacobiMatrix.jacobiMoment`: the moment sequence `sₙ = (τⁿ e₀)₀`.
* `TauCeti.JacobiMatrix.jacobiMeasures`: the solutions of its moment problem.

## Main statements

* `TauCeti.JacobiMatrix.jacobiExpr_iterate_single_apply_of_lt`,
  `TauCeti.JacobiMatrix.jacobiExpr_iterate_single_apply_self`: `(τᵏ e₀)ₙ = 0` for `k < n`, and
  `(τᵏ e₀)ₖ = a₀ ⋯ aₖ₋₁`; `TauCeti.JacobiMatrix.jacobiExpr_iterate_single_apply_eq_zero`:
  `(τᵏ e₀)ₙ = 0` for `n > m` when `aₘ = 0`.
* `TauCeti.JacobiMatrix.apply_X_pow_mul_firstKind`: `L(Xᵏ pₙ) = (τᵏ e₀)ₙ` for a functional with
  the moments of the Jacobi matrix, for every real sequence `a`.
* `TauCeti.JacobiMatrix.apply_firstKind_mul_firstKind`: such a functional satisfies
  `L(pₘ pₙ) = δₘₙ` when `aⱼ ≠ 0` for `j < min m n`. When no `aₙ` vanishes,
  `TauCeti.JacobiMatrix.forall_apply_X_pow_eq_jacobiMoment_iff_apply_firstKind_mul_firstKind`
  is the converse, and `TauCeti.JacobiMatrix.forall_apply_X_pow_eq_jacobiMoment_iff_apply_firstKind`
  characterizes such functionals by `L(pₙ) = δₙ₀` alone.
* `TauCeti.JacobiMatrix.mem_jacobiMeasures_iff`: when no `aₙ` vanishes, a measure solves the moment
  problem exactly when `∫ pₘ pₙ dμ = δₘₙ` (Schmüdgen 2017, Theorem 5.14); no integrability is
  assumed, since `TauCeti.JacobiMatrix.integrable_pow_of_integral_firstKind_mul_firstKind`
  derives finite moments from orthonormality alone.
  `TauCeti.JacobiMatrix.integral_firstKind_mul_firstKind` gives `∫ pₘ pₙ dμ = δₘₙ` for a solution
  when only `aⱼ ≠ 0` for `j < min m n`.
  `TauCeti.JacobiMatrix.mem_jacobiMeasures_iff_integral_firstKind`: when no `aₙ` vanishes, a
  measure with finite moments solves the moment problem exactly when `∫ pₙ dμ = δₙ₀`.
* `TauCeti.JacobiMatrix.exists_ne_zero_ae_eval_eq_zero_of_mem_jacobiMeasures`: if some `aₘ`
  vanishes, every solution is concentrated on the zeros of a nonzero polynomial.
* `TauCeti.JacobiMatrix.polynomialsDense_of_mem_jacobiMeasures_of_apply_eq_zero`: if some `aₘ`
  vanishes, the polynomials are dense in `L²` of every solution.
* `TauCeti.JacobiMatrix.memLp_firstKind` places each `pₙ` in complex `L²(μ)` for a solution `μ`.
  `TauCeti.JacobiMatrix.orthonormal_toLp_firstKind` gives orthonormality there on the indices
  `n` with `aⱼ ≠ 0` for every `j < n`.
* `TauCeti.JacobiMatrix.jacobiMeasures_nonempty`: the moment problem has a solution (Schmüdgen
  2017, Theorem 5.14), for all real sequences `a` and `b`.
* `TauCeti.JacobiMatrix.jacobiMoment_add`: `s_{j+k} = ⟪τʲ e₀, τᵏ e₀⟫`, from the Green sum, and
  `TauCeti.JacobiMatrix.sq_prod_le_jacobiMoment`: the moment bound `(a₀ ⋯ aₙ₋₁)² ≤ s₂ₙ`
  (Schmüdgen 2017, (6.11)), for all real sequences `a` and `b`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  §5.3, pp. 102–104, and p. 132.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory

namespace TauCeti.JacobiMatrix

/-- The moment sequence of the Jacobi matrix, `sₙ = (τⁿ e₀)₀` (Schmüdgen 2017, §5.3, p. 103).
The entries of `τⁿ e₀` are real (`jacobiExpr_iterate_single_apply_im`), so taking the real part
loses nothing; `s₀ = 1`. -/
def jacobiMoment (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((jacobiExpr a b)^[n] (Pi.single 0 1) 0).re

/-- The solutions of the moment problem of the Jacobi matrix: the probability measures on `ℝ`
with finite moments `∫ xⁿ dμ = sₙ`. -/
def jacobiMeasures (a b : ℕ → ℝ) : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧
    ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x, x ^ n ∂μ = jacobiMoment a b n}

section Vectors

variable (a b : ℕ → ℝ)

theorem jacobiMoment_def (n : ℕ) :
    jacobiMoment a b n = ((jacobiExpr a b)^[n] (Pi.single 0 1) 0).re := (rfl)

/-! ### The vectors `τᵏ e₀` -/

/-- The entries of `τᵏ e₀` are real. -/
@[simp]
theorem jacobiExpr_iterate_single_apply_im (k n : ℕ) :
    ((jacobiExpr a b)^[k] (Pi.single 0 1) n).im = 0 := by
  induction k generalizing n with
  | zero => rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  | succ k ih =>
    rw [Function.iterate_succ_apply', jacobiExpr_apply]
    cases n <;> simp [ih]

/-- The vector `τᵏ e₀` vanishes beyond the index `k`. -/
theorem jacobiExpr_iterate_single_apply_of_lt {k n : ℕ} (h : k < n) :
    (jacobiExpr a b)^[k] (Pi.single 0 1) n = 0 := by
  induction k generalizing n with
  | zero => exact Pi.single_eq_of_ne (by omega) _
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply', jacobiExpr_apply, jacobiSeq_succ, ih (by omega),
      ih (by omega), ih (by omega)]
    simp

/-- The `k`-th entry of `τᵏ e₀` is `a₀ ⋯ aₖ₋₁`. -/
theorem jacobiExpr_iterate_single_apply_self (k : ℕ) :
    (jacobiExpr a b)^[k] (Pi.single 0 1) k = ∏ j ∈ range k, (a j : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', jacobiExpr_apply, jacobiSeq_succ, ih,
      jacobiExpr_iterate_single_apply_of_lt a b (by omega : k < k + 2),
      jacobiExpr_iterate_single_apply_of_lt a b (by omega : k < k + 1), prod_range_succ]
    ring

/-- If the off-diagonal entry at index `m` vanishes, the vectors `τᵏ e₀` vanish beyond the
index `m`. -/
theorem jacobiExpr_iterate_single_apply_eq_zero {m n : ℕ} (hm : a m = 0) (hmn : m < n) (k : ℕ) :
    (jacobiExpr a b)^[k] (Pi.single 0 1) n = 0 := by
  induction k generalizing n with
  | zero => exact Pi.single_eq_of_ne (by omega) _
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply', jacobiExpr_apply, jacobiSeq_succ, ih (by omega),
      ih (by omega)]
    rcases (Nat.lt_succ_iff.mp hmn).lt_or_eq with h | rfl
    · rw [ih h]
      simp
    · rw [hm]
      simp

/-! ### The first moments -/

@[simp]
theorem jacobiMoment_zero : jacobiMoment a b 0 = 1 := by
  simp [jacobiMoment_def]

@[simp]
theorem jacobiMoment_one : jacobiMoment a b 1 = b 0 := by
  simp [jacobiMoment_def]

@[simp]
theorem jacobiMoment_two : jacobiMoment a b 2 = b 0 ^ 2 + a 0 ^ 2 := by
  simp [jacobiMoment_def, Function.iterate_succ_apply']
  ring

/-! ### The moments as inner products -/

/-- `(τ^{j+k} e₀)₀ = ∑ₘ (τʲ e₀)ₘ (τᵏ e₀)ₘ`, the symmetry of the Jacobi expression on the finitely
supported vectors `τʲ e₀`. -/
theorem jacobiExpr_iterate_add_single_apply_zero (j k : ℕ) :
    (jacobiExpr a b)^[j + k] (Pi.single 0 1) 0 =
      ∑ m ∈ range (j + 1),
        (jacobiExpr a b)^[j] (Pi.single 0 1) m * (jacobiExpr a b)^[k] (Pi.single 0 1) m := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    have hz {m : ℕ} (hm : j < m) := jacobiExpr_iterate_single_apply_of_lt a b hm
    -- The Green sum of `τʲ e₀` and `τᵏ e₀` up to `j + 1`: its Wronskian term and the last
    -- summand on the right vanish, since `τʲ e₀` is zero beyond the index `j`.
    have hG : ∑ m ∈ range (j + 2), jacobiExpr a b ((jacobiExpr a b)^[j] (Pi.single 0 1)) m *
          (jacobiExpr a b)^[k] (Pi.single 0 1) m =
        ∑ m ∈ range (j + 1), (jacobiExpr a b)^[j] (Pi.single 0 1) m *
          jacobiExpr a b ((jacobiExpr a b)^[k] (Pi.single 0 1)) m := by
      have h := sum_jacobiExpr_mul_sub a b ((jacobiExpr a b)^[j] (Pi.single 0 1))
        ((jacobiExpr a b)^[k] (Pi.single 0 1)) (j + 1)
      rw [sum_sub_distrib, wronskian_def, hz (by omega : j < j + 1 + 1), hz j.lt_succ_self,
        zero_mul, zero_mul, sub_zero, mul_zero, sub_eq_zero] at h
      rw [h, sum_range_succ, hz j.lt_succ_self, zero_mul, add_zero]
    rw [show j + 1 + k = j + (k + 1) by omega, ih]
    simpa only [Function.iterate_succ_apply'] using hG.symm

/-- The moments are the inner products `s_{j+k} = ⟪τʲ e₀, τᵏ e₀⟫`, a finite sum since `τʲ e₀`
vanishes beyond the index `j`. -/
theorem jacobiMoment_add (j k : ℕ) :
    jacobiMoment a b (j + k) =
      ∑ m ∈ range (j + 1),
        ((jacobiExpr a b)^[j] (Pi.single 0 1) m).re *
          ((jacobiExpr a b)^[k] (Pi.single 0 1) m).re := by
  simp [jacobiMoment_def, jacobiExpr_iterate_add_single_apply_zero, Complex.re_sum,
    Complex.mul_re]

/-- **The moment bound** (Schmüdgen 2017, (6.11)): `(a₀ ⋯ aₙ₋₁)² ≤ s₂ₙ`, for all real sequences
`a` and `b`. -/
theorem sq_prod_le_jacobiMoment (n : ℕ) :
    (∏ j ∈ range n, a j) ^ 2 ≤ jacobiMoment a b (2 * n) := by
  rw [two_mul, jacobiMoment_add, sum_range_succ, jacobiExpr_iterate_single_apply_self,
    ← Complex.ofReal_prod, Complex.ofReal_re, sq]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ mul_self_nonneg _)

end Vectors

/-! ### Linear functionals with the moments of a Jacobi matrix -/

section Functional

variable {a b : ℕ → ℝ} {L : ℝ[X] →ₗ[ℝ] ℝ}

/-- The monic recurrence gives the coordinates of `τᵏ e₀` multiplied by the product of the
off-diagonal entries, without dividing by any of them. -/
theorem apply_X_pow_mul_monicThreeTerm (hL : ∀ k, L (X ^ k) = jacobiMoment a b k) (k n : ℕ) :
    L (X ^ k * monicThreeTerm b (fun j ↦ a (j - 1) ^ 2) n) =
      (∏ j ∈ range n, a j) * ((jacobiExpr a b)^[k] (Pi.single 0 1) n).re := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [hL, jacobiMoment_def]
  | one =>
    rw [monicThreeTerm_one, mul_sub, ← pow_succ, mul_comm _ (C _), ← smul_eq_C_mul,
      map_sub, map_smul, hL, hL, jacobiMoment_def, jacobiMoment_def,
      Function.iterate_succ_apply', jacobiExpr_apply, jacobiSeq_zero]
    simp
  | more n ih₀ ih₁ =>
    let q := monicThreeTerm b (fun j ↦ a (j - 1) ^ 2)
    have e : X ^ k * q (n + 2) = X ^ (k + 1) * q (n + 1) -
        b (n + 1) • (X ^ k * q (n + 1)) - a n ^ 2 • (X ^ k * q n) := by
      simp only [q, monicThreeTerm_add_two, Nat.add_sub_cancel, smul_eq_C_mul]
      ring
    rw [e, map_sub, map_sub, map_smul, map_smul, ih₁, ih₁, ih₀,
      Function.iterate_succ_apply', jacobiExpr_apply, jacobiSeq_succ]
    simp only [Complex.add_re, Complex.re_ofReal_mul, smul_eq_mul, prod_range_succ]
    ring

/-- A linear functional on `ℝ[X]` with the moments `L(Xᵏ) = sₖ` of the Jacobi matrix satisfies
`L(Xᵏ pₙ) = (τᵏ e₀)ₙ`. This holds for every real sequence `a`. -/
theorem apply_X_pow_mul_firstKind (hL : ∀ k, L (X ^ k) = jacobiMoment a b k) (k n : ℕ) :
    L (X ^ k * firstKind a b n) = ((jacobiExpr a b)^[k] (Pi.single 0 1) n).re := by
  rw [firstKind_eq_C_mul_monicThreeTerm, mul_left_comm, ← smul_eq_C_mul, map_smul,
    apply_X_pow_mul_monicThreeTerm hL, smul_eq_mul, ← mul_assoc]
  by_cases hp : ∏ j ∈ range n, a j = 0
  · obtain ⟨j, hj, ha⟩ := prod_eq_zero_iff.1 hp
    rw [jacobiExpr_iterate_single_apply_eq_zero a b ha (mem_range.1 hj), Complex.zero_re, mul_zero]
  · rw [inv_mul_cancel₀ hp, one_mul]

/-- A linear functional on `ℝ[X]` with `L(pₙ) = δₙ₀` satisfies `L(Xᵏ pₙ) = (τᵏ e₀)ₙ`, when
`a₀, …, aₙ₊ₖ₋₁` do not vanish. -/
theorem apply_X_pow_mul_firstKind_of_apply_firstKind
    (hL : ∀ n, L (firstKind a b n) = if n = 0 then 1 else 0) {k n : ℕ}
    (ha : ∀ j < n + k, a j ≠ 0) :
    L (X ^ k * firstKind a b n) = ((jacobiExpr a b)^[k] (Pi.single 0 1) n).re := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, one_mul, hL, Function.iterate_zero_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  | succ k ih =>
    rw [Function.iterate_succ_apply', jacobiExpr_apply]
    cases n with
    | zero =>
      simp only [X_pow_succ_mul_firstKind_zero (ha 0 (by omega)), ← smul_eq_C_mul, map_add,
        map_smul, ih (n := 1) fun j hj ↦ ha j (by omega),
        ih (n := 0) fun j hj ↦ ha j (by omega), jacobiSeq_zero, Complex.add_re,
        Complex.re_ofReal_mul, smul_eq_mul]
    | succ n =>
      simp only [X_pow_succ_mul_firstKind_succ (ha (n + 1) (by omega)), ← smul_eq_C_mul, map_add,
        map_smul, ih (n := n + 2) fun j hj ↦ ha j (by omega),
        ih (n := n + 1) fun j hj ↦ ha j (by omega), ih (n := n) fun j hj ↦ ha j (by omega),
        jacobiSeq_succ, Complex.add_re, Complex.re_ofReal_mul, smul_eq_mul]

/-- When no `aₙ` vanishes, a linear functional on `ℝ[X]` has the moments of the Jacobi matrix
exactly when `L(pₙ) = δₙ₀`. -/
theorem forall_apply_X_pow_eq_jacobiMoment_iff_apply_firstKind (ha : ∀ n, a n ≠ 0) :
    (∀ k, L (X ^ k) = jacobiMoment a b k) ↔
      ∀ n, L (firstKind a b n) = if n = 0 then 1 else 0 := by
  refine ⟨fun hL n ↦ ?_, fun hL k ↦ ?_⟩
  · rw [← one_mul (firstKind a b n), ← pow_zero X, apply_X_pow_mul_firstKind hL,
      Function.iterate_zero_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  · rw [← mul_one (X ^ k), ← firstKind_zero a b,
      apply_X_pow_mul_firstKind_of_apply_firstKind hL fun j _ ↦ ha j, jacobiMoment_def]

/-- A linear functional with the moments of the Jacobi matrix annihilates `f pₙ` for every
polynomial `f` of degree less than `n`. This holds for every real sequence `a`. -/
theorem apply_mul_firstKind_of_degree_lt (hL : ∀ k, L (X ^ k) = jacobiMoment a b k) {f : ℝ[X]}
    {n : ℕ} (hf : f.degree < n) : L (f * firstKind a b n) = 0 := by
  rcases eq_or_ne f 0 with rfl | hf₀
  · simp
  have hfn : f.natDegree < n := (natDegree_lt_iff_degree_lt hf₀).2 hf
  rw [as_sum_range_C_mul_X_pow f, sum_mul, map_sum]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [mul_assoc, ← smul_eq_C_mul, map_smul, apply_X_pow_mul_firstKind hL,
    jacobiExpr_iterate_single_apply_of_lt a b (by rw [mem_range] at hi; omega), Complex.zero_re,
    smul_zero]

/-- A linear functional with the moments of the Jacobi matrix satisfies `L(pₙ²) = 1`, when
`a₀, …, aₙ₋₁` do not vanish. -/
theorem apply_firstKind_mul_self (hL : ∀ k, L (X ^ k) = jacobiMoment a b k) {n : ℕ}
    (ha : ∀ j < n, a j ≠ 0) : L (firstKind a b n * firstKind a b n) = 1 := by
  nth_rw 1 [as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (natDegree_firstKind_le a b n))]
  rw [sum_mul, map_sum, sum_range_succ, sum_eq_zero fun i hi ↦ by
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, apply_X_pow_mul_firstKind hL,
      jacobiExpr_iterate_single_apply_of_lt a b (mem_range.mp hi), Complex.zero_re, smul_zero]]
  rw [zero_add, mul_assoc, ← smul_eq_C_mul, map_smul, apply_X_pow_mul_firstKind hL,
    jacobiExpr_iterate_single_apply_self, ← Complex.ofReal_prod, Complex.ofReal_re,
    coeff_firstKind_self, smul_eq_mul]
  exact inv_mul_cancel₀ (prod_ne_zero_iff.2 fun j hj ↦ ha j (mem_range.mp hj))

/-- A linear functional with the moments of the Jacobi matrix makes the polynomials of the first
kind orthonormal, `L(pₘ pₙ) = δₘₙ`, when `aⱼ ≠ 0` for `j < min m n`. -/
theorem apply_firstKind_mul_firstKind (hL : ∀ k, L (X ^ k) = jacobiMoment a b k) {m n : ℕ}
    (ha : ∀ j < min m n, a j ≠ 0) :
    L (firstKind a b m * firstKind a b n) = if m = n then 1 else 0 := by
  have hlt {m n : ℕ} (h : m < n) : L (firstKind a b m * firstKind a b n) = 0 :=
    apply_mul_firstKind_of_degree_lt hL <| (degree_le_natDegree).trans_lt <| by
      exact_mod_cast (natDegree_firstKind_le a b m).trans_lt h
  rcases lt_trichotomy m n with h | rfl | h
  · simp [hlt h, h.ne]
  · simp [apply_firstKind_mul_self hL fun j hj ↦ ha j (by rwa [min_self])]
  · simp [mul_comm (firstKind a b m), hlt h, h.ne']

/-- When no `aₙ` vanishes, a linear functional on `ℝ[X]` has the moments of the Jacobi matrix
exactly when it makes the polynomials of the first kind orthonormal. -/
theorem forall_apply_X_pow_eq_jacobiMoment_iff_apply_firstKind_mul_firstKind
    (ha : ∀ n, a n ≠ 0) :
    (∀ k, L (X ^ k) = jacobiMoment a b k) ↔
      ∀ m n, L (firstKind a b m * firstKind a b n) = if m = n then 1 else 0 := by
  refine ⟨fun hL m n ↦ apply_firstKind_mul_firstKind hL fun j _ ↦ ha j, fun hL ↦ ?_⟩
  rw [forall_apply_X_pow_eq_jacobiMoment_iff_apply_firstKind ha]
  intro n
  simpa [eq_comm (a := 0)] using hL 0 n

/-- When an off-diagonal entry vanishes, a nonzero polynomial annihilates the moment functional
under multiplication by every polynomial. -/
theorem exists_ne_zero_forall_apply_mul_eq_zero (hL : ∀ k, L (X ^ k) = jacobiMoment a b k)
    {m : ℕ} (hm : a m = 0) : ∃ q : ℝ[X], q ≠ 0 ∧ ∀ p, L (p * q) = 0 := by
  refine ⟨monicThreeTerm b (fun j ↦ a (j - 1) ^ 2) (m + 1),
    (monic_monicThreeTerm _ _ _).ne_zero, fun p ↦ ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul,
      apply_X_pow_mul_monicThreeTerm hL, prod_range_succ, hm, mul_zero, zero_mul, smul_zero]

end Functional

/-! ### The solutions of the moment problem -/

section Measures

variable {a b : ℕ → ℝ} {μ : Measure ℝ}

/-- Unfolding the membership in the solution set of the moment problem. -/
theorem mem_jacobiMeasures :
    μ ∈ jacobiMeasures a b ↔ IsProbabilityMeasure μ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x, x ^ n ∂μ = jacobiMoment a b n :=
  Iff.rfl

/-- A measure with finite moments solves the moment problem of the Jacobi matrix exactly when the
Riesz functional of its moments has the moments of the Jacobi matrix. -/
private theorem mem_jacobiMeasures_iff_rieszFunctional
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) :
    μ ∈ jacobiMeasures a b ↔ ∀ k, rieszFunctional (moment id · μ) (X ^ k) = jacobiMoment a b k := by
  simp only [mem_jacobiMeasures, rieszFunctional_X_pow, moment_def, Pi.pow_apply, id_eq]
  refine ⟨fun h k ↦ (h.2 k).2, fun h ↦ ⟨⟨?_⟩, fun n ↦ ⟨hμ n, h n⟩⟩⟩
  have h0 := h 0
  rw [jacobiMoment_zero] at h0
  simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using h0

/-- The moment problem of a Jacobi matrix has a solution, for all real sequences `a` and `b`
(Schmüdgen 2017, Theorem 5.14 and Remark 5.15, for `aₙ > 0`). -/
theorem jacobiMeasures_nonempty (a b : ℕ → ℝ) : (jacobiMeasures a b).Nonempty := by
  -- The Hankel matrix of the moments is the Gram matrix of the vectors `τʲ e₀`.
  have h : (Matrix.of fun i j : ℕ ↦ jacobiMoment a b (i + j)).PosSemidef := by
    refine (posSemidef_hankel_iff_forall_posSemidef_hankelMatrix _).2 fun n ↦ ?_
    let V : Matrix (Fin n) (Fin n) ℝ :=
      .of fun j m ↦ ((jacobiExpr a b)^[j] (Pi.single 0 1) m).re
    have hV : hankelMatrix (jacobiMoment a b) n = V * V.conjTranspose := by
      ext j k
      rw [hankelMatrix_apply, jacobiMoment_add, Matrix.mul_apply]
      simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ ((jacobiExpr a b)^[j] (Pi.single 0 1) m).re *
        ((jacobiExpr a b)^[k] (Pi.single 0 1) m).re) n]
      refine sum_subset (range_subset_range.2 j.isLt) fun m _ hm ↦ ?_
      rw [jacobiExpr_iterate_single_apply_of_lt a b (by rw [mem_range] at hm; omega),
        Complex.zero_re, zero_mul]
    rw [hV]
    exact Matrix.posSemidef_self_mul_conjTranspose V
  obtain ⟨μ, hμ⟩ := (posSemidef_hankel_iff_exists_represents _).1 h
  refine ⟨μ, (mem_jacobiMeasures_iff_rieszFunctional hμ.integrable_pow).2 fun k ↦ ?_⟩
  simpa [moment_def] using hμ.integral_pow k

/-- A measure with finite moments is a solution of the moment problem of the Jacobi matrix if and
only if `∫ pₙ dμ = δₙ₀`, when no `aₙ` vanishes. -/
theorem mem_jacobiMeasures_iff_integral_firstKind (ha : ∀ n, a n ≠ 0)
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) :
    μ ∈ jacobiMeasures a b ↔
      ∀ n, ∫ x, (firstKind a b n).eval x ∂μ = if n = 0 then 1 else 0 := by
  simp only [OrthogonalPolynomials.integral_eval_eq_rieszFunctional_moment hμ]
  rw [mem_jacobiMeasures_iff_rieszFunctional hμ,
    forall_apply_X_pow_eq_jacobiMoment_iff_apply_firstKind ha]

/-- The polynomials of the first kind are orthonormal in `L²(μ)` for every solution `μ` of the
moment problem: `∫ pₘ pₙ dμ = δₘₙ` when `aⱼ ≠ 0` for `j < min m n`. -/
theorem integral_firstKind_mul_firstKind (hμ : μ ∈ jacobiMeasures a b) {m n : ℕ}
    (ha : ∀ j < min m n, a j ≠ 0) :
    ∫ x, (firstKind a b m).eval x * (firstKind a b n).eval x ∂μ = if m = n then 1 else 0 := by
  have hint (k : ℕ) := (mem_jacobiMeasures.1 hμ).2 k |>.1
  simp only [← eval_mul, OrthogonalPolynomials.integral_eval_eq_rieszFunctional_moment hint]
  exact apply_firstKind_mul_firstKind ((mem_jacobiMeasures_iff_rieszFunctional hint).1 hμ) ha

/-- For a solution `μ`, each polynomial of the first kind belongs to complex `L²(μ)`. -/
theorem memLp_firstKind (hμ : μ ∈ jacobiMeasures a b) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (((firstKind a b n).eval x : ℝ) : ℂ)) 2 μ :=
  memLp_algebraMap_eval_of_forall_integrable_pow (𝕜 := ℂ) (g := fun x ↦ x)
    ENNReal.ofNat_ne_top (fun k ↦ ((mem_jacobiMeasures.1 hμ).2 k).1) _

/-- For a solution `μ`, the polynomials `pₙ` with `aⱼ ≠ 0` for all `j < n` are orthonormal in the
complex space `L²(μ)`. -/
theorem orthonormal_toLp_firstKind (hμ : μ ∈ jacobiMeasures a b) :
    Orthonormal ℂ fun n : {n : ℕ // ∀ j < n, a j ≠ 0} ↦ (memLp_firstKind hμ n).toLp _ := by
  refine orthonormal_iff_ite.2 fun m n ↦ ?_
  have h := integral_firstKind_mul_firstKind hμ (m := m) (n := n)
    fun j hj ↦ m.property j (hj.trans_le (min_le_left _ _))
  rw [L2.toLp_inner_of_ae_eq (memLp_firstKind hμ m) (memLp_firstKind hμ n).coeFn_toLp]
  simp only [RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal, h, Subtype.ext_iff]
  split_ifs <;> simp

/-- A measure for which the polynomials of the first kind are orthonormal in `L²(μ)` has finite
moments: every monomial `xᵏ` is `μ`-integrable. -/
theorem integrable_pow_of_integral_firstKind_mul_firstKind
    (h : ∀ m n : ℕ,
      ∫ x, (firstKind a b m).eval x * (firstKind a b n).eval x ∂μ = if m = n then 1 else 0)
    (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) μ := by
  -- No `aₙ` vanishes, since otherwise `pₙ₊₁ = 0`; so every `xᵏ pₙ` lies in `L²(μ)` by the
  -- three-term relation, and `xᵏ = (xᵏ p₀) p₀`.
  have ha (n : ℕ) : a n ≠ 0 := fun hn ↦ by
    have h0 : firstKind a b (n + 1) = 0 := by
      rw [firstKind_eq_C_mul_monicThreeTerm, prod_eq_zero (mem_range.2 n.lt_succ_self) hn,
        inv_zero, map_zero, zero_mul]
    simpa [h0] using h (n + 1) (n + 1)
  have hp (n : ℕ) : MemLp (fun x ↦ (firstKind a b n).eval x) 2 μ :=
    (memLp_two_iff_integrable_sq (Polynomial.continuous _).aestronglyMeasurable).2 <|
      .of_integral_ne_zero <| by simp [sq, h n n]
  have hX (k n : ℕ) : MemLp (fun x ↦ (X ^ k * firstKind a b n).eval x) 2 μ := by
    induction k generalizing n with
    | zero => simpa using hp n
    | succ k ih =>
      cases n with
      | zero =>
        simp only [X_pow_succ_mul_firstKind_zero (ha 0), eval_add, eval_mul (p := C _), eval_C]
        exact ((ih 1).const_mul (a 0)).add ((ih 0).const_mul (b 0))
      | succ n =>
        simp only [X_pow_succ_mul_firstKind_succ (ha (n + 1)), eval_add, eval_mul (p := C _),
          eval_C]
        exact (((ih (n + 2)).const_mul (a (n + 1))).add ((ih (n + 1)).const_mul (b (n + 1)))).add
          ((ih n).const_mul (a n))
  simpa [Pi.mul_def] using (hX k 0).integrable_mul (hp 0)

/-- **Orthonormality characterization of the solutions** (Schmüdgen 2017, Theorem 5.14): when no
`aₙ` vanishes, a measure solves the moment problem of the Jacobi matrix exactly when the
polynomials of the first kind are orthonormal in `L²(μ)`. -/
theorem mem_jacobiMeasures_iff (ha : ∀ n, a n ≠ 0) :
    μ ∈ jacobiMeasures a b ↔ ∀ m n : ℕ,
      ∫ x, (firstKind a b m).eval x * (firstKind a b n).eval x ∂μ = if m = n then 1 else 0 := by
  by_cases hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ
  · simp only [← eval_mul, OrthogonalPolynomials.integral_eval_eq_rieszFunctional_moment hμ]
    rw [mem_jacobiMeasures_iff_rieszFunctional hμ,
      forall_apply_X_pow_eq_jacobiMoment_iff_apply_firstKind_mul_firstKind ha]
  · exact ⟨fun h ↦ absurd (fun n ↦ (h.2 n).1) hμ,
      fun h ↦ absurd (integrable_pow_of_integral_firstKind_mul_firstKind h) hμ⟩

/-- If `aₘ = 0`, then every solution of the moment problem of the Jacobi matrix is concentrated on
the zeros of a nonzero real polynomial. -/
theorem exists_ne_zero_ae_eval_eq_zero_of_mem_jacobiMeasures (hμ : μ ∈ jacobiMeasures a b) {m : ℕ}
    (hm : a m = 0) : ∃ q : ℝ[X], q ≠ 0 ∧ ∀ᵐ x ∂μ, q.eval x = 0 := by
  have hint := fun n ↦ ((mem_jacobiMeasures.1 hμ).2 n).1
  obtain ⟨q, hq, hall⟩ := exists_ne_zero_forall_apply_mul_eq_zero
    ((mem_jacobiMeasures_iff_rieszFunctional hint).1 hμ) hm
  refine ⟨q, hq, ?_⟩
  have h0 := (OrthogonalPolynomials.pairing_self_eq_zero_iff hint).1
    ((OrthogonalPolynomials.pairing_eq_rieszFunctional_moment hint _ _).trans (hall q))
  filter_upwards [Measure.support_mem_ae] with x hx using h0 x hx

/-- If some `aₘ` vanishes, then the polynomials are dense in `L²(μ)` for every solution `μ` of the
moment problem of the Jacobi matrix. -/
theorem polynomialsDense_of_mem_jacobiMeasures_of_apply_eq_zero (hμ : μ ∈ jacobiMeasures a b)
    {m : ℕ} (hm : a m = 0) : μ.PolynomialsDense := by
  have : IsProbabilityMeasure μ := (mem_jacobiMeasures.1 hμ).1
  obtain ⟨q, hq, h⟩ := exists_ne_zero_ae_eval_eq_zero_of_mem_jacobiMeasures hμ hm
  have hfin : {x | q.eval x = 0}.Finite :=
    q.roots.toFinset.finite_toSet.subset fun x hx ↦ by simpa [hq] using hx
  obtain ⟨l, hl⟩ := hfin.bddBelow
  obtain ⟨u, hu⟩ := hfin.bddAbove
  exact Measure.polynomialsDense_of_ae_mem_Icc (h.mono fun x hx ↦ ⟨hl hx, hu hx⟩)

end Measures

/-! ### Checks -/

section Checks

variable (a b : ℕ → ℝ)

-- Check: `s₃ = b₀³ + 2a₀²b₀ + a₀²b₁` (Schmüdgen 2017, p. 103).
example : jacobiMoment a b 3 = b 0 ^ 3 + 2 * a 0 ^ 2 * b 0 + a 0 ^ 2 * b 1 := by
  simp [jacobiMoment_def, Function.iterate_succ_apply']
  ring

end Checks

end TauCeti.JacobiMatrix
