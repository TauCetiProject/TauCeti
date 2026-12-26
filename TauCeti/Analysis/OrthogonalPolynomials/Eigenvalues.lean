/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi

/-!
# The Jacobi matrix of an orthogonal system and the zeros as eigenvalues

Let `p` be an orthogonal system of an orthogonality measure `μ`, with leading coefficients `k_n`
and three-term recurrence `x p_n = a_n p_{n+1} + b_n p_n + c_n p_{n-1}` (`X_mul_eq_recurrence`).
Its `n × n` *Jacobi matrix* is the tridiagonal matrix `J_n = jacobiMatrix a b c n`, with the `b_i`
on the diagonal, the `a_i` above it and the `c_i` below it (DLMF 18.2.18). The recurrence says
that, for every real `x`, the vector `v(x) = (p_0(x), …, p_{n-1}(x))` satisfies the truncated
eigenvector relation `J_n v(x) = x v(x) - a_{n-1} p_n(x) e_{n-1}`, and that `p_n / k_n` is the
characteristic polynomial of `J_n`. So the zeros of `p_n` are eigenvalues of `J_n`, with
eigenvector `v(x)`.

For the orthonormal system the coefficients are `a_k = c_{k+1} = √β_{k+1}` and `b_k = α_k`, so its
Jacobi matrix `orthonormalJacobiMatrix μ n` is symmetric, with `α_0, …, α_{n-1}` on the diagonal
and `√β_1, …, √β_{n-1}` beside it. Its characteristic polynomial is `monic μ n`, and as a real
symmetric matrix its eigenvalues are real: they are the zeros of `monic μ n`, and their decreasing
enumeration `Matrix.IsHermitian.eigenvalues₀`, read backwards, is `zeros μ n`.

## Main definitions

* `TauCeti.OrthogonalPolynomials.orthonormalJacobiMatrix μ n`: the symmetric Jacobi matrix `J_n`
  of `μ`, with diagonal `α_k` and off-diagonal entries `√β_k`.

## Main results

* `IsOrthogonal.eq_C_leadingCoeff_mul_charpoly_jacobiMatrix`: `p_n = k_n · charpoly (J_n)`, for a
  measure with finite moments whose support has at least `n` points.
* `IsOrthogonal.jacobiMatrix_mulVec_eval`: the truncated eigenvector relation
  `J_n v(x) = x v(x) - a_{n-1} p_n(x) e_{n-1}`.
* `IsOrthogonal.hasEigenvector_jacobiMatrix`: at a zero `x` of `p_n`, `v(x)` is an eigenvector of
  `J_n` with eigenvalue `x`.
* `charpoly_jacobiMatrix_one_alpha_beta`: `monic μ n` is the characteristic polynomial of the
  monic Jacobi matrix, with `1` above the diagonal, `α_k` on it and `β_k` below it, again when the
  support has at least `n` points.
* `jacobiMatrix_orthonormal`: the Jacobi matrix of the orthonormal system is
  `orthonormalJacobiMatrix μ n`.
* `charpoly_orthonormalJacobiMatrix_of_le_encard`: for a measure with finite moments whose
  support has at least `n` points, the characteristic polynomial of `orthonormalJacobiMatrix μ n`
  is `monic μ n`; `charpoly_orthonormalJacobiMatrix` is the case of an orthogonality measure.
* `roots_monic_eq_map_eigenvalues`: the roots of `monic μ n` are the eigenvalues of the symmetric
  Jacobi matrix.
* `zeros_eq_eigenvalues₀_rev_of_le_encard`: for a measure with finite moments whose support has at
  least `n` points, `zeros μ n` is the increasing enumeration of these eigenvalues;
  `zeros_eq_eigenvalues₀_rev` is the case of an orthogonality measure.
* `hasEigenvector_orthonormalJacobiMatrix_zeros`: `(q_0(x), …, q_{n-1}(x))`, for the orthonormal
  polynomials `q_k` and a zero `x` of `monic μ n`, is an eigenvector of the symmetric Jacobi
  matrix with eigenvalue `x`.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, (1.3.18), Definition 1.30 and Theorem 1.31, pp. 13–14.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 2.2.4, p. 24.
* NIST Digital Library of Mathematical Functions, 18.2.18, <https://dlmf.nist.gov/18.2.E18>.
-/

public section

open MeasureTheory Polynomial
open scoped Matrix

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]}

/-! ## The Jacobi matrix of an orthogonal system -/

namespace IsOrthogonal

/-- **An orthogonal system from the characteristic polynomials of its Jacobi matrices**
(Ismail, Theorem 2.2.4, for the monic case). For an orthogonal system `p` of a measure with
finite moments whose support has at least `n` points, `p_n = k_n · charpoly (J_n)`, where `k_n` is
the leading coefficient of `p_n` and `J_n = jacobiMatrix a b c n` is the Jacobi matrix of the
recurrence coefficients of `p`. -/
theorem eq_C_leadingCoeff_mul_charpoly_jacobiMatrix
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (hp : IsOrthogonal μ p) {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) :
    p n = C (p n).leadingCoeff * (jacobiMatrix (recA p) (recB μ p) (recC μ p) n).charpoly := by
  rw [charpoly_jacobiMatrix]
  exact hp.eq_C_leadingCoeff_mul_monicThreeTerm hint hn

/-- **The truncated eigenvector relation** (Gautschi, (1.3.18)). For an orthogonal system `p` of
a measure with finite moments whose support has more than `n` points, its Jacobi matrix
`J_{n+1} = jacobiMatrix a b c (n + 1)` and every real `x`, the vector
`v(x) = (p_0(x), …, p_n(x))` satisfies `J_{n+1} v(x) = x v(x) - a_n p_{n+1}(x) e_n`, `e_n` being
the last vector of the standard basis. -/
theorem jacobiMatrix_mulVec_eval (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hp : IsOrthogonal μ p) {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) (x : ℝ) :
    jacobiMatrix (recA p) (recB μ p) (recC μ p) (n + 1) *ᵥ (fun i ↦ (p i).eval x) =
      x • (fun i : Fin (n + 1) ↦ (p i).eval x) -
        Pi.single (Fin.last n) (recA p n * (p (n + 1)).eval x) := by
  refine jacobiMatrix_mulVec_eq_smul_sub_single (w := fun k ↦ (p k).eval x) _ _ _ ?_
    (fun m hm ↦ ?_)
  · simpa using congrArg (eval x)
      (hp.X_mul_eq_of_lt_encard hint (n := 0) ((Nat.cast_le.2 n.zero_le).trans_lt hn))
  · simpa using congrArg (eval x)
      (hp.X_mul_eq_of_lt_encard hint (n := m + 1) ((Nat.cast_le.2 hm).trans_lt hn))

/-- **The zeros of `p_{n+1}` are eigenvalues of `J_{n+1}`** (Gautschi, (1.3.18)). For an
orthogonal system `p` of a measure with finite moments whose support has more than `n` points, and
a zero `x` of `p_{n+1}`, the vector `(p_0(x), …, p_n(x))` is an eigenvector of its Jacobi matrix
`J_{n+1}` with eigenvalue `x`. -/
theorem hasEigenvector_jacobiMatrix (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hp : IsOrthogonal μ p) {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {x : ℝ}
    (hx : (p (n + 1)).IsRoot x) :
    Module.End.HasEigenvector (jacobiMatrix (recA p) (recB μ p) (recC μ p) (n + 1)).mulVecLin x
      (fun i ↦ (p i).eval x) := by
  refine hasEigenvector_jacobiMatrix_of_recurrence (w := fun k ↦ (p k).eval x) _ _ _ ?_
    (fun m hm ↦ ?_) hx.eq_zero ?_
  · simpa using congrArg (eval x)
      (hp.X_mul_eq_of_lt_encard hint (n := 0) ((Nat.cast_le.2 n.zero_le).trans_lt hn))
  · simpa using congrArg (eval x)
      (hp.X_mul_eq_of_lt_encard hint (n := m + 1) ((Nat.cast_le.2 hm).trans_lt hn))
  · rw [hp.eq_C_leadingCoeff_zero, eval_C]
    exact leadingCoeff_ne_zero.2 (hp.ne_zero 0)

end IsOrthogonal

/-- **The monic Jacobi matrix.** For a measure with finite moments whose support has at least `n`
points, `monic μ n` is the characteristic polynomial of the Jacobi matrix with `1` above the
diagonal, `α_0, …, α_{n-1}` on it and `β_1, …, β_{n-1}` below it. -/
theorem charpoly_jacobiMatrix_one_alpha_beta (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (jacobiMatrix 1 (alpha μ) (beta μ) n).charpoly = monic μ n := by
  rw [charpoly_jacobiMatrix, monic_eq_monicThreeTerm_of_le_encard hint hn]
  simp only [Pi.one_apply, one_mul]

/-! ## The symmetric Jacobi matrix of a measure -/

/-- The *Jacobi matrix* `J_n` of a measure `μ` (Gautschi, Definition 1.30): the symmetric
tridiagonal `n × n` matrix with the recurrence coefficients `α_0, …, α_{n-1}` of `μ` on the
diagonal and `√β_1, …, √β_{n-1}` beside it. It is the Jacobi matrix of the orthonormal system
(`jacobiMatrix_orthonormal`), and for an orthogonality measure its characteristic polynomial is
`monic μ n` (`charpoly_orthonormalJacobiMatrix`). -/
noncomputable def orthonormalJacobiMatrix (μ : Measure ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  jacobiMatrix (fun k ↦ √(beta μ (k + 1))) (alpha μ) (fun k ↦ √(beta μ k)) n

/-- The Jacobi matrix of a measure is the Jacobi matrix with `√β_{k+1}` above the diagonal,
`α_k` on it and `√β_k` below it. -/
theorem orthonormalJacobiMatrix_def (μ : Measure ℝ) (n : ℕ) :
    orthonormalJacobiMatrix μ n =
      jacobiMatrix (fun k ↦ √(beta μ (k + 1))) (alpha μ) (fun k ↦ √(beta μ k)) n :=
  (rfl)

/-- The Jacobi matrix of a measure is symmetric. -/
theorem isSymm_orthonormalJacobiMatrix (μ : Measure ℝ) (n : ℕ) :
    (orthonormalJacobiMatrix μ n).IsSymm :=
  isSymm_jacobiMatrix_shift (alpha μ) (fun k ↦ √(beta μ k)) n

/-- The Jacobi matrix of a measure is Hermitian. -/
theorem isHermitian_orthonormalJacobiMatrix (μ : Measure ℝ) (n : ℕ) :
    (orthonormalJacobiMatrix μ n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_orthonormalJacobiMatrix μ n)

/-- **The Jacobi matrix of the orthonormal system** (Gautschi, Definition 1.30). For every
measure, the Jacobi matrix `jacobiMatrix a b c n` of the recurrence coefficients of the
orthonormal polynomials is the symmetric matrix `orthonormalJacobiMatrix μ n`. -/
theorem jacobiMatrix_orthonormal (μ : Measure ℝ) (n : ℕ) :
    jacobiMatrix (recA (orthonormal μ)) (recB μ (orthonormal μ)) (recC μ (orthonormal μ)) n =
      orthonormalJacobiMatrix μ n := by
  exact jacobiMatrix_congr (fun k _ ↦ recA_orthonormal μ k) (fun k _ ↦ recB_orthonormal μ k)
    fun k _ _ ↦ recC_orthonormal μ k

/-- **The characteristic polynomial of the Jacobi matrix of a finite support.** For a measure with
finite moments whose support has at least `n` points, the characteristic polynomial of the
symmetric Jacobi matrix `orthonormalJacobiMatrix μ n` is `monic μ n`. -/
theorem charpoly_orthonormalJacobiMatrix_of_le_encard
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (orthonormalJacobiMatrix μ n).charpoly = monic μ n := by
  rw [orthonormalJacobiMatrix_def, monic_eq_monicThreeTerm_of_le_encard hint hn]
  exact charpoly_jacobiMatrix_sqrt _ _ fun k _ _ ↦ beta_nonneg μ k

/-- **The characteristic polynomial of the Jacobi matrix.** For an orthogonality measure, the
characteristic polynomial of `orthonormalJacobiMatrix μ n` is the monic orthogonal polynomial
`monic μ n`. -/
theorem charpoly_orthonormalJacobiMatrix (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    (orthonormalJacobiMatrix μ n).charpoly = monic μ n :=
  charpoly_orthonormalJacobiMatrix_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-! ## The zeros as eigenvalues -/

/-- **The zeros are the eigenvalues of the Jacobi matrix** (Gautschi, Theorem 1.31; DLMF 18.2.18).
For a measure with finite moments whose support has at least `n` points, the roots of `monic μ n`,
counted with multiplicity, are the eigenvalues of the symmetric Jacobi matrix
`orthonormalJacobiMatrix μ n`. -/
theorem roots_monic_eq_map_eigenvalues (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (monic μ n).roots =
      Multiset.map (isHermitian_orthonormalJacobiMatrix μ n).eigenvalues Finset.univ.val := by
  rw [← charpoly_orthonormalJacobiMatrix_of_le_encard hint hn,
    (isHermitian_orthonormalJacobiMatrix μ n).roots_charpoly_eq_eigenvalues,
    RCLike.ofReal_real_eq_id, Function.id_comp]

/-- **The zeros are the sorted eigenvalues of the Jacobi matrix** (Gautschi, Theorem 1.31). For a
measure with finite moments whose support has at least `n` points, the `i`-th smallest zero of
`monic μ n` is the `i`-th smallest eigenvalue of the symmetric Jacobi matrix
`orthonormalJacobiMatrix μ n`: `Matrix.IsHermitian.eigenvalues₀` lists the eigenvalues in
decreasing order, so this is its entry of index `n - 1 - i`. -/
theorem zeros_eq_eigenvalues₀_rev_of_le_encard
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (i : Fin n) :
    zeros μ n i = (isHermitian_orthonormalJacobiMatrix μ n).eigenvalues₀
      (Fin.cast (Fintype.card_fin n).symm i.rev) := by
  set hJ := isHermitian_orthonormalJacobiMatrix μ n
  set e : Fin n → ℝ := fun j ↦ hJ.eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm j.rev)
  -- the eigenvalues are simple, since the entries `√β_{k+1}` above the diagonal do not vanish
  have he_mono : StrictMono e := hJ.eigenvalues₀_rev_strictMono_of_jacobiMatrix fun k hk ↦
    (Real.sqrt_pos.2 (beta_pos_of_lt_encard hint ((Nat.cast_lt.2 hk).trans_le hn))).ne'
  -- each eigenvalue is a zero of `monic μ n = ∏ k, (X - λ_k)`
  have hroot (j : Fin n) : e j ∈ (monic μ n).roots := by
    rw [← charpoly_orthonormalJacobiMatrix_of_le_encard hint hn, hJ.roots_charpoly_eq_eigenvalues₀,
      RCLike.ofReal_real_eq_id, Function.id_comp]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  have hrange : Set.range e = Set.range (zeros μ n) := by
    refine Set.eq_of_subset_of_ncard_le (fun x ⟨j, hj⟩ ↦ ?_) ?_ (Set.finite_range _)
    · exact (mem_roots_monic_iff_of_le_encard hint hn).1 (hj ▸ hroot j)
    · rw [Set.ncard_range_of_injective he_mono.injective,
        Set.ncard_range_of_injective (zeros_strictMono_of_le_encard hint hn).injective]
  rw [← (he_mono.range_inj_of_wellFoundedLT (zeros_strictMono_of_le_encard hint hn)).1 hrange]

/-- **The zeros are the sorted eigenvalues of the Jacobi matrix** (Gautschi, Theorem 1.31). For an
orthogonality measure, the `i`-th smallest zero of `monic μ n` is the `i`-th smallest eigenvalue
of the symmetric Jacobi matrix `orthonormalJacobiMatrix μ n`: `Matrix.IsHermitian.eigenvalues₀`
lists the eigenvalues in decreasing order, so this is its entry of index `n - 1 - i`. -/
theorem zeros_eq_eigenvalues₀_rev (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (i : Fin n) :
    zeros μ n i = (isHermitian_orthonormalJacobiMatrix μ n).eigenvalues₀
      (Fin.cast (Fintype.card_fin n).symm i.rev) :=
  zeros_eq_eigenvalues₀_rev_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) i

/-- **The eigenvectors of the Jacobi matrix** (Gautschi, (1.3.18) and Theorem 1.31). For an
orthogonality measure, the values `(q_0(x), …, q_{n-1}(x))` of the orthonormal polynomials at a zero
`x` of `monic μ n` form an eigenvector of the symmetric Jacobi matrix `orthonormalJacobiMatrix μ n`
with eigenvalue `x`. -/
theorem hasEigenvector_orthonormalJacobiMatrix_zeros (hμ : IsOrthogonalityMeasure μ) {n : ℕ}
    (i : Fin n) :
    Module.End.HasEigenvector (orthonormalJacobiMatrix μ n).mulVecLin (zeros μ n i)
      (fun j ↦ (orthonormal μ j).eval (zeros μ n i)) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
  rw [← jacobiMatrix_orthonormal]
  refine (orthonormal_spec hμ).1.hasEigenvector_jacobiMatrix hμ.integrable_pow
    (by simp [hμ.encard_support]) ?_
  rw [IsRoot.def, orthonormal_def, eval_mul, hμ.eval_monic_zeros, mul_zero]

end TauCeti.OrthogonalPolynomials
