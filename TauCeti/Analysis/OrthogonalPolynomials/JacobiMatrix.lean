/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
public import TauCeti.Analysis.OrthogonalPolynomials.Zeros

/-!
# The Jacobi matrix of a measure and the zeros as eigenvalues

Let `p` be an orthogonal system of an orthogonality measure `μ` on `ℝ`, with leading coefficients
`k_n` and the coefficients `a_n = recA p n`, `b_n = recB μ p n`, `c_n = recC μ p n` of the second
form `x p_n = a_n p_{n+1} + b_n p_n + c_n p_{n-1}` of its three-term recurrence. The truncated
Jacobi matrix `J_n = jacobiMatrix a b c n` has `b_i` on the diagonal, `a_i` at `(i, i + 1)` and
`c_i` at `(i, i - 1)` (DLMF 18.2.18). Then:

* `p_n = k_n charpoly J_n`;
* with `v(x) = (p_0(x), …, p_n(x))`, the truncated eigenvector relation
  `J_{n+1} v(x) = x v(x) - a_n p_{n+1}(x) e_n` holds (Gautschi, (1.3.18), p. 13;
  DLMF 18.2.11_9), so every zero `x` of `p_n` is an eigenvalue of `J_n` with the eigenvector
  `(p_0(x), …, p_{n-1}(x))`;
* for the orthonormal system, `J_n` is the symmetric matrix with diagonal `α_k` and off-diagonal
  entries `√β_k` (Gautschi, Definition 1.30, p. 13), whose characteristic polynomial is
  `monic μ n`. As a real symmetric matrix it is Hermitian, so the multiset of its eigenvalues is
  the multiset of roots of `monic μ n`, and the increasing enumeration `zeros μ n` of the zeros is
  the reversed decreasing enumeration `Matrix.IsHermitian.eigenvalues₀` of the eigenvalues
  (Gautschi, Theorem 1.31, p. 13; DLMF 18.2.18).

## Main results

* `IsOrthogonalityMeasure.eq_C_leadingCoeff_mul_charpoly_jacobiMatrix`: `p_n = k_n charpoly J_n`.
* `IsOrthogonalityMeasure.jacobiMatrix_mulVec_eval`: the truncated eigenvector relation.
* `IsOrthogonalityMeasure.hasEigenvector_jacobiMatrix`: a zero `x` of `p_n` is an eigenvalue of
  `J_n`, with eigenvector `(p_0(x), …, p_{n-1}(x))`.
* `jacobiMatrix_orthonormal`: the Jacobi matrix of the orthonormal system has diagonal `α_k` and
  off-diagonal entries `√β_k`.
* `isSymm_jacobiMatrix_sqrt_beta`, `isHermitian_jacobiMatrix_sqrt_beta`: this matrix is symmetric,
  for every measure.
* `IsOrthogonalityMeasure.charpoly_jacobiMatrix_sqrt_beta`: its characteristic polynomial is
  `monic μ n`.
* `IsOrthogonalityMeasure.roots_monic_eq_eigenvalues`: the roots of `monic μ n` are the
  eigenvalues of the symmetric Jacobi matrix, with multiplicity.
* `IsOrthogonalityMeasure.roots_monic_eq_eigenvalues₀`: the same with the decreasing enumeration
  `Matrix.IsHermitian.eigenvalues₀`.
* `IsOrthogonalityMeasure.zeros_eq_eigenvalues₀`: `zeros μ n i` is the `i`-th smallest
  eigenvalue.

The truncated eigenvector relation and the eigenvectors are instances of the algebraic statements
`TauCeti.jacobiMatrix_mulVec_of_recurrence` and `TauCeti.hasEigenvector_jacobiMatrix_of_recurrence`
on sequences that satisfy a three-term recurrence.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, (1.3.18), Definition 1.30 and Theorem 1.31, p. 13.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 2.2.4, p. 24.
* *NIST Digital Library of Mathematical Functions*, 18.2.11_9 and 18.2.18.
-/

public section

open MeasureTheory Polynomial
open scoped Matrix

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]}

/-! ## The symmetric Jacobi matrix of a measure -/

/-- The Jacobi matrix with diagonal `α_k` and off-diagonal entries `√β_k` is symmetric, for every
measure `μ`. -/
theorem isSymm_jacobiMatrix_sqrt_beta (μ : Measure ℝ) (n : ℕ) :
    (jacobiMatrix (fun i ↦ √(beta μ (i + 1))) (alpha μ) (fun i ↦ √(beta μ i)) n).IsSymm :=
  (isSymm_jacobiMatrix_iff _ _ _).2 fun k hk _ ↦ by rw [Nat.sub_add_cancel hk]

/-- The Jacobi matrix with diagonal `α_k` and off-diagonal entries `√β_k` is Hermitian, for every
measure `μ`. -/
theorem isHermitian_jacobiMatrix_sqrt_beta (μ : Measure ℝ) (n : ℕ) :
    (jacobiMatrix (fun i ↦ √(beta μ (i + 1))) (alpha μ) (fun i ↦ √(beta μ i)) n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_jacobiMatrix_sqrt_beta μ n)

/-- **The Jacobi matrix of the orthonormal system** (Gautschi, Definition 1.30). For every
measure, the Jacobi matrix of the coefficients of the second form of the recurrence
of the orthonormal polynomials is the symmetric matrix with diagonal `α_k` and off-diagonal
entries `√β_k`. -/
theorem jacobiMatrix_orthonormal (μ : Measure ℝ) (n : ℕ) :
    jacobiMatrix (recA (orthonormal μ)) (recB μ (orthonormal μ)) (recC μ (orthonormal μ)) n =
      jacobiMatrix (fun i ↦ √(beta μ (i + 1))) (alpha μ) (fun i ↦ √(beta μ i)) n := by
  have hc : recC μ (orthonormal μ) = fun i ↦ √(beta μ i) := funext fun i ↦ by
    cases i with
    | zero => rw [recC_zero, beta_zero, Real.sqrt_zero]
    | succ i => exact recC_orthonormal μ i
  rw [funext (recA_orthonormal μ), funext (recB_orthonormal μ), hc]

namespace IsOrthogonalityMeasure

variable (hμ : IsOrthogonalityMeasure μ)
include hμ

/-! ## The Jacobi matrix of an orthogonal system -/

/-- **The orthogonal polynomials are characteristic polynomials** (Ismail, Theorem 2.2.4;
DLMF 18.2.18). For an orthogonal system `p` of an orthogonality measure,
`p_n = k_n charpoly J_n`, where `k_n` is the leading coefficient of `p n` and `J_n` is the Jacobi
matrix of the coefficients `a`, `b`, `c` of the second form of the recurrence. -/
theorem eq_C_leadingCoeff_mul_charpoly_jacobiMatrix (hp : IsOrthogonal μ p) (n : ℕ) :
    p n = C (p n).leadingCoeff * (jacobiMatrix (recA p) (recB μ p) (recC μ p) n).charpoly := by
  have hk (m : ℕ) : C (recA p m) * C (p (m + 1)).leadingCoeff = C (p m).leadingCoeff := by
    rw [← C_mul, recA_def, div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 (hp.ne_zero _))]
  have ha (m : ℕ) : C (recA p m) ≠ 0 :=
    C_ne_zero.2 (recA_ne_zero (hp.ne_zero m) (hp.ne_zero _))
  have h₀ := hp.zero_eq_C_leadingCoeff
  rw [charpoly_jacobiMatrix]
  induction n using Nat.twoStepInduction with
  | zero => rw [monicThreeTerm_zero, mul_one, ← h₀]
  | one =>
    -- `a₀ p₁ = (x - b₀) p₀` by the recurrence at `n = 0`, and `a₀ k₁ = k₀`.
    refine mul_left_cancel₀ (ha 0) ?_
    rw [monicThreeTerm_one]
    linear_combination -(X_mul_eq_recurrence hμ hp 0).1 + (X - C (recB μ p 0)) * h₀ -
      (X - C (recB μ p 0)) * hk 0
  | more n ih₀ ih₁ =>
    -- `a_{n+1} p_{n+2} = (x - b_{n+1}) p_{n+1} - c_{n+1} p_n`, with `a_{n+1} k_{n+2} = k_{n+1}`
    -- and `a_n k_{n+1} = k_n`.
    refine mul_left_cancel₀ (ha (n + 1)) ?_
    rw [monicThreeTerm_add_two, Nat.add_sub_cancel, C_mul]
    set M := monicThreeTerm (recB μ p) fun k ↦ recA p (k - 1) * recC μ p k
    linear_combination -(X_mul_eq_recurrence hμ hp n).2 + (X - C (recB μ p (n + 1))) * ih₁ -
      C (recC μ p (n + 1)) * ih₀ +
      (C (recA p n) * C (recC μ p (n + 1)) * M n - (X - C (recB μ p (n + 1))) * M (n + 1)) *
        hk (n + 1) + C (recC μ p (n + 1)) * M n * hk n

/-- The recurrence `x p_0 = a_0 p_1 + b_0 p_0` at a point. -/
private theorem eval_mul_eq_recurrence_zero (hp : IsOrthogonal μ p) (x : ℝ) :
    x * (p 0).eval x = recA p 0 * (p 1).eval x + recB μ p 0 * (p 0).eval x := by
  simpa only [eval_mul, eval_X, eval_add, eval_C] using
    congrArg (eval x) (X_mul_eq_recurrence hμ hp 0).1

/-- The recurrence `x p_{n+1} = a_{n+1} p_{n+2} + b_{n+1} p_{n+1} + c_{n+1} p_n` at a point. -/
private theorem eval_mul_eq_recurrence_succ (hp : IsOrthogonal μ p) (n : ℕ) (x : ℝ) :
    x * (p (n + 1)).eval x = recA p (n + 1) * (p (n + 2)).eval x +
      recB μ p (n + 1) * (p (n + 1)).eval x + recC μ p (n + 1) * (p n).eval x := by
  simpa only [eval_mul, eval_X, eval_add, eval_C] using
    congrArg (eval x) (X_mul_eq_recurrence hμ hp n).2

/-- **The truncated eigenvector relation** (Gautschi, (1.3.18); DLMF 18.2.11_9). For an
orthogonal system `p` of an orthogonality measure and `v(x) = (p_0(x), …, p_n(x))`,
`J_{n+1} v(x) = x v(x) - a_n p_{n+1}(x) e_n`, where `J_{n+1}` is the Jacobi matrix of the
coefficients of the second form of the recurrence and `e_n` is the last unit vector. -/
theorem jacobiMatrix_mulVec_eval (hp : IsOrthogonal μ p) (n : ℕ) (x : ℝ) :
    jacobiMatrix (recA p) (recB μ p) (recC μ p) (n + 1) *ᵥ (fun i ↦ (p i).eval x) =
      x • (fun i : Fin (n + 1) ↦ (p i).eval x) -
        Pi.single (Fin.last n) (recA p n * (p (n + 1)).eval x) :=
  jacobiMatrix_mulVec_of_recurrence (u := fun i ↦ (p i).eval x) _ _ _
    (eval_mul_eq_recurrence_zero hμ hp x) fun i _ ↦ eval_mul_eq_recurrence_succ hμ hp i x

/-- **A zero of `p_n` is an eigenvalue of `J_n`** (Gautschi, (1.3.18); DLMF 18.2.11_9). For an
orthogonal system `p` of an orthogonality measure and a zero `x` of `p n`, the vector
`(p_0(x), …, p_{n-1}(x))` is an eigenvector of the Jacobi matrix `J_n` of the coefficients of the
second form of the recurrence, with eigenvalue `x`. -/
theorem hasEigenvector_jacobiMatrix (hp : IsOrthogonal μ p) {n : ℕ} {x : ℝ}
    (hx : (p n).eval x = 0) :
    Module.End.HasEigenvector (jacobiMatrix (recA p) (recB μ p) (recC μ p) n).mulVecLin x
      (fun i ↦ (p i).eval x) :=
  hasEigenvector_jacobiMatrix_of_recurrence (u := fun i ↦ (p i).eval x) _ _ _
    (eval_mul_eq_recurrence_zero hμ hp x) (fun i _ ↦ eval_mul_eq_recurrence_succ hμ hp i x)
    (hp.eval_zero_ne_zero x) hx

/-! ## The zeros as eigenvalues -/

/-- **The characteristic polynomial of the symmetric Jacobi matrix.** For an orthogonality
measure, the Jacobi matrix with diagonal `α_k` and off-diagonal entries `√β_k` has the
characteristic polynomial `monic μ n`. -/
theorem charpoly_jacobiMatrix_sqrt_beta (n : ℕ) :
    (jacobiMatrix (fun i ↦ √(beta μ (i + 1))) (alpha μ) (fun i ↦ √(beta μ i)) n).charpoly =
      monic μ n := by
  rw [charpoly_jacobiMatrix, monic_eq_monicThreeTerm hμ]
  refine monicThreeTerm_congr (fun _ _ ↦ rfl) fun k hk _ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  rw [Nat.add_sub_cancel, Real.mul_self_sqrt (beta_pos hμ k).le]

/-- **The zeros are the eigenvalues** (Gautschi, Theorem 1.31; DLMF 18.2.18). For an
orthogonality measure, the multiset of roots of `monic μ n` is the multiset of eigenvalues of the
symmetric Jacobi matrix with diagonal `α_k` and off-diagonal entries `√β_k`. -/
theorem roots_monic_eq_eigenvalues (n : ℕ) :
    (monic μ n).roots =
      Finset.univ.val.map (isHermitian_jacobiMatrix_sqrt_beta μ n).eigenvalues := by
  rw [← hμ.charpoly_jacobiMatrix_sqrt_beta,
    (isHermitian_jacobiMatrix_sqrt_beta μ n).roots_charpoly_eq_eigenvalues,
    RCLike.ofReal_real_eq_id, Function.id_comp]

/-- The multiset of roots of `monic μ n` is the multiset of the eigenvalues of the symmetric Jacobi
matrix with diagonal `α_k` and off-diagonal entries `√β_k`, in the decreasing enumeration
`Matrix.IsHermitian.eigenvalues₀`, for an orthogonality measure. -/
theorem roots_monic_eq_eigenvalues₀ (n : ℕ) :
    (monic μ n).roots =
      Finset.univ.val.map (isHermitian_jacobiMatrix_sqrt_beta μ n).eigenvalues₀ := by
  rw [← hμ.charpoly_jacobiMatrix_sqrt_beta,
    (isHermitian_jacobiMatrix_sqrt_beta μ n).roots_charpoly_eq_eigenvalues₀,
    RCLike.ofReal_real_eq_id, Function.id_comp]

/-- **The zeros in increasing order are the eigenvalues in increasing order** (Gautschi,
Theorem 1.31). For an orthogonality measure, `zeros μ n i`, the `i`-th smallest zero of
`monic μ n`, is the `i`-th smallest eigenvalue of the symmetric Jacobi matrix with diagonal `α_k`
and off-diagonal entries `√β_k`: Mathlib's `Matrix.IsHermitian.eigenvalues₀` lists the eigenvalues
in decreasing order, so this is its entry at the reversed index. -/
theorem zeros_eq_eigenvalues₀ (n : ℕ) (i : Fin n) :
    zeros μ n i = (isHermitian_jacobiMatrix_sqrt_beta μ n).eigenvalues₀
      (Fin.cast (Fintype.card_fin n).symm i.rev) := by
  set hJ := isHermitian_jacobiMatrix_sqrt_beta μ n
  have hroots := hμ.roots_monic_eq_eigenvalues₀ n
  set g : Fin n → ℝ := fun i ↦ hJ.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)
  have hinj : Function.Injective hJ.eigenvalues₀ :=
    Fintype.nodup_map_univ_iff_injective.1 (hroots ▸ hμ.nodup_roots_monic n)
  have hg : StrictMono g := fun i j hij ↦
    (hJ.eigenvalues₀_antitone (Fin.cast_le_cast _ |>.2 (Fin.rev_le_rev.2 hij.le))).lt_of_ne
      (hinj.ne (by simpa using hij.ne))
  -- both enumerations are increasing with the same range, the set of roots of `monic μ n`
  refine congrFun ((hμ.zeros_strictMono n).range_inj_of_wellFoundedLT hg |>.1 ?_) i
  ext x
  rw [Set.mem_range, ← mem_roots_monic_iff hμ, hroots, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_univ, true_and, Set.mem_range, g]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨(Fin.cast (Fintype.card_fin n) j).rev, by simpa using hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨_, hj⟩⟩

end IsOrthogonalityMeasure

end TauCeti.OrthogonalPolynomials
