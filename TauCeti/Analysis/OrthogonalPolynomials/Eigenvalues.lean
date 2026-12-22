/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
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

* `IsOrthogonal.eq_C_leadingCoeff_mul_monicThreeTerm`: `p_n / k_n` is the recurrence polynomial
  with coefficients `α_k = b_k` and `β_k = a_{k-1} c_k`.
* `IsOrthogonal.eq_C_leadingCoeff_mul_charpoly_jacobiMatrix`: `p_n = k_n · charpoly (J_n)`.
* `IsOrthogonal.jacobiMatrix_mulVec_eval`: the truncated eigenvector relation
  `J_n v(x) = x v(x) - a_{n-1} p_n(x) e_{n-1}`.
* `IsOrthogonal.hasEigenvector_jacobiMatrix`: at a zero `x` of `p_n`, `v(x)` is an eigenvector of
  `J_n` with eigenvalue `x`.
* `charpoly_jacobiMatrix_one_alpha_beta`: `monic μ n` is the characteristic polynomial of the
  monic Jacobi matrix, with `1` above the diagonal, `α_k` on it and `β_k` below it.
* `jacobiMatrix_orthonormal`: the Jacobi matrix of the orthonormal system is
  `orthonormalJacobiMatrix μ n`.
* `charpoly_orthonormalJacobiMatrix`: its characteristic polynomial is `monic μ n`.
* `roots_monic_eq_map_eigenvalues`: the roots of `monic μ n` are the eigenvalues of the symmetric
  Jacobi matrix.
* `zeros_eq_eigenvalues₀`: `zeros μ n` is the increasing enumeration of these eigenvalues.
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

/-- The constant member `p 0` of an orthogonal system is its leading coefficient `k_0`. -/
private theorem eq_C_leadingCoeff_zero (hp : IsOrthogonal μ p) : p 0 = C (p 0).leadingCoeff :=
  (eq_C_of_natDegree_eq_zero (hp.natDegree_eq 0)).trans (by rw [hp.coeff_self])

/-- **The monic form of the recurrence of an orthogonal system.** For an orthogonal system `p` of
an orthogonality measure, with leading coefficients `k_n` and recurrence coefficients `a_n`,
`b_n`, `c_n`, the monic polynomial `p_n / k_n` is the recurrence polynomial with coefficients
`α_k = b_k` and `β_k = a_{k-1} c_k`. -/
theorem eq_C_leadingCoeff_mul_monicThreeTerm (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) (n : ℕ) :
    p n = C (p n).leadingCoeff *
      monicThreeTerm (recB μ p) (fun k ↦ recA p (k - 1) * recC μ p k) n := by
  have hk (m : ℕ) : (p m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero m)
  have ha (m : ℕ) : recA p m ≠ 0 := recA_ne_zero (hp.ne_zero m) (hp.ne_zero (m + 1))
  -- `a_m k_{m+1} = k_m`, since `a_m = k_m / k_{m+1}`
  have hak (m : ℕ) : C (recA p m) * C (p (m + 1)).leadingCoeff = C (p m).leadingCoeff := by
    rw [← C_mul, recA_def, div_mul_cancel₀ _ (hk _)]
  induction n using Nat.twoStepInduction with
  | zero => rw [monicThreeTerm_zero, mul_one, ← hp.eq_C_leadingCoeff_zero]
  | one =>
    have h := (X_mul_eq_recurrence hμ hp 0).1
    rw [hp.eq_C_leadingCoeff_zero] at h
    refine mul_left_cancel₀ (C_ne_zero.2 (ha 0)) ?_
    rw [monicThreeTerm_one, ← mul_assoc, hak 0]
    linear_combination -h
  | more n ih₀ ih₁ =>
    have h := (X_mul_eq_recurrence hμ hp n).2
    refine mul_left_cancel₀ (C_ne_zero.2 (ha (n + 1))) ?_
    rw [monicThreeTerm_add_two, Nat.add_sub_cancel, C_mul]
    set Q := monicThreeTerm (recB μ p) (fun k ↦ recA p (k - 1) * recC μ p k)
    -- substitute `p_m = k_m Q_m` into the recurrence `x p_{n+1} = a_{n+1} p_{n+2} + ⋯` and use
    -- `a_{n+1} k_{n+2} = k_{n+1}` and `a_n k_{n+1} = k_n`
    linear_combination -h + (X - C (recB μ p (n + 1))) * ih₁ - C (recC μ p (n + 1)) * ih₀ +
      (-(X - C (recB μ p (n + 1))) * Q (n + 1) + C (recA p n) * C (recC μ p (n + 1)) * Q n) *
        hak (n + 1) + C (recC μ p (n + 1)) * Q n * hak n

/-- **An orthogonal system from the characteristic polynomials of its Jacobi matrices**
(Ismail, Theorem 2.2.4, for the monic case). For an orthogonal system `p` of an orthogonality
measure, `p_n = k_n · charpoly (J_n)`, where `k_n` is the leading coefficient of `p_n` and
`J_n = jacobiMatrix a b c n` is the Jacobi matrix of the recurrence coefficients of `p`. -/
theorem eq_C_leadingCoeff_mul_charpoly_jacobiMatrix (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) (n : ℕ) :
    p n = C (p n).leadingCoeff * (jacobiMatrix (recA p) (recB μ p) (recC μ p) n).charpoly := by
  rw [charpoly_jacobiMatrix]
  exact hp.eq_C_leadingCoeff_mul_monicThreeTerm hμ n

/-- **The truncated eigenvector relation** (Gautschi, (1.3.18)). For an orthogonal system `p` of
an orthogonality measure, its Jacobi matrix `J_{n+1} = jacobiMatrix a b c (n + 1)` and every real
`x`, the vector `v(x) = (p_0(x), …, p_n(x))` satisfies `J_{n+1} v(x) = x v(x) - a_n p_{n+1}(x) e_n`,
`e_n` being the last vector of the standard basis. -/
theorem jacobiMatrix_mulVec_eval (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p)
    (n : ℕ) (x : ℝ) :
    jacobiMatrix (recA p) (recB μ p) (recC μ p) (n + 1) *ᵥ (fun i ↦ (p i).eval x) =
      x • (fun i : Fin (n + 1) ↦ (p i).eval x) -
        Pi.single (Fin.last n) (recA p n * (p (n + 1)).eval x) := by
  -- extend `v(x)` by zero beyond the index `n`, as the `jacobiMatrix_mulVec_apply` lemmas ask
  set w : ℕ → ℝ := fun k ↦ if k ≤ n then (p k).eval x else 0 with hw
  have hwn : w (n + 1) = 0 := by simp [hw]
  have hv : (fun i : Fin (n + 1) ↦ (p i).eval x) = fun i : Fin (n + 1) ↦ w i :=
    funext fun i ↦ by simp [hw, Nat.le_of_lt_succ i.isLt]
  -- the recurrence, evaluated at `x`
  have h₀ : x * (p 0).eval x = recA p 0 * (p 1).eval x + recB μ p 0 * (p 0).eval x := by
    simpa using congrArg (eval x) (X_mul_eq_recurrence hμ hp 0).1
  have h₁ (m : ℕ) : x * (p (m + 1)).eval x = recA p (m + 1) * (p (m + 2)).eval x +
      recB μ p (m + 1) * (p (m + 1)).eval x + recC μ p (m + 1) * (p m).eval x := by
    simpa using congrArg (eval x) (X_mul_eq_recurrence hμ hp m).2
  rw [hv]
  ext ⟨i, hi⟩
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp only [Fin.ext_iff, Fin.val_last]
  cases i with
  | zero =>
    rw [jacobiMatrix_mulVec_apply_zero _ _ _ hwn hi]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [hw, zero_add, le_refl, ↓reduceIte, show ¬1 ≤ 0 by omega, mul_zero, add_zero]
      linarith
    · simp only [hw, zero_le, ↓reduceIte, Nat.one_le_iff_ne_zero.2 hn.ne', hn.ne, sub_zero]
      linarith
  | succ i =>
    rw [jacobiMatrix_mulVec_apply_succ _ _ _ hwn (by omega)]
    rcases (show i + 1 < n ∨ i + 1 = n by omega) with h | rfl
    · simp only [hw, show i ≤ n by omega, h.le, show i + 2 ≤ n by omega, ↓reduceIte, h.ne,
        sub_zero]
      linarith [h₁ i]
    · simp only [hw, show i ≤ i + 1 by omega, le_refl, show ¬i + 2 ≤ i + 1 by omega,
        ↓reduceIte, mul_zero, add_zero]
      linarith [h₁ i]

/-- **The zeros of `p_{n+1}` are eigenvalues of `J_{n+1}`** (Gautschi, (1.3.18)). For an
orthogonal system `p` of an orthogonality measure and a zero `x` of `p_{n+1}`, the vector
`(p_0(x), …, p_n(x))` is an eigenvector of its Jacobi matrix `J_{n+1}` with eigenvalue `x`. -/
theorem hasEigenvector_jacobiMatrix (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p)
    {n : ℕ} {x : ℝ} (hx : (p (n + 1)).IsRoot x) :
    Module.End.HasEigenvector (jacobiMatrix (recA p) (recB μ p) (recC μ p) (n + 1)).mulVecLin x
      (fun i ↦ (p i).eval x) := by
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h ↦ ?_⟩
  · rw [Matrix.mulVecLin_apply, hp.jacobiMatrix_mulVec_eval hμ, hx.eq_zero, mul_zero,
      Pi.single_zero, sub_zero]
  · have h₀ := congrFun h 0
    rw [Fin.val_zero, hp.eq_C_leadingCoeff_zero, eval_C, Pi.zero_apply] at h₀
    exact leadingCoeff_ne_zero.2 (hp.ne_zero 0) h₀

end IsOrthogonal

/-- **The monic Jacobi matrix.** For an orthogonality measure, `monic μ n` is the characteristic
polynomial of the Jacobi matrix with `1` above the diagonal, `α_0, …, α_{n-1}` on it and
`β_1, …, β_{n-1}` below it. -/
theorem charpoly_jacobiMatrix_one_alpha_beta (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    (jacobiMatrix 1 (alpha μ) (beta μ) n).charpoly = monic μ n := by
  rw [charpoly_jacobiMatrix, monic_eq_monicThreeTerm hμ]
  simp only [Pi.one_apply, one_mul]

/-! ## The symmetric Jacobi matrix of a measure -/

/-- The *Jacobi matrix* `J_n` of a measure `μ` (Gautschi, Definition 1.30): the symmetric
tridiagonal `n × n` matrix with the recurrence coefficients `α_0, …, α_{n-1}` of `μ` on the
diagonal and `√β_1, …, √β_{n-1}` beside it. For an orthogonality measure it is the Jacobi matrix
of the orthonormal system (`jacobiMatrix_orthonormal`), and its characteristic polynomial is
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
  (isSymm_jacobiMatrix_iff _ _ _).2 fun k hk _ ↦ by rw [Nat.sub_add_cancel hk]

/-- The Jacobi matrix of a measure is Hermitian. -/
theorem isHermitian_orthonormalJacobiMatrix (μ : Measure ℝ) (n : ℕ) :
    (orthonormalJacobiMatrix μ n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_orthonormalJacobiMatrix μ n)

/-- **The Jacobi matrix of the orthonormal system** (Gautschi, Definition 1.30). For an
orthogonality measure, the Jacobi matrix `jacobiMatrix a b c n` of the recurrence coefficients of
the orthonormal polynomials is the symmetric matrix `orthonormalJacobiMatrix μ n`. -/
theorem jacobiMatrix_orthonormal (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    jacobiMatrix (recA (orthonormal μ)) (recB μ (orthonormal μ)) (recC μ (orthonormal μ)) n =
      orthonormalJacobiMatrix μ n := by
  refine jacobiMatrix_congr (fun k _ ↦ recA_orthonormal μ k) (fun k _ ↦ recB_orthonormal μ k)
    fun k hk _ ↦ ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact recC_orthonormal hμ j

/-- **The characteristic polynomial of the Jacobi matrix.** For an orthogonality measure, the
characteristic polynomial of `orthonormalJacobiMatrix μ n` is the monic orthogonal polynomial
`monic μ n`. -/
theorem charpoly_orthonormalJacobiMatrix (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    (orthonormalJacobiMatrix μ n).charpoly = monic μ n := by
  rw [orthonormalJacobiMatrix_def, charpoly_jacobiMatrix, monic_eq_monicThreeTerm hμ]
  refine monicThreeTerm_congr (fun _ _ ↦ rfl) fun k hk _ ↦ ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Real.mul_self_sqrt (beta_pos hμ j).le]

/-! ## The zeros as eigenvalues -/

/-- **The zeros are the eigenvalues of the Jacobi matrix** (Gautschi, Theorem 1.31; DLMF 18.2.18).
For an orthogonality measure, the roots of `monic μ n`, counted with multiplicity, are the
eigenvalues of the symmetric Jacobi matrix `orthonormalJacobiMatrix μ n`. -/
theorem roots_monic_eq_map_eigenvalues (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    (monic μ n).roots =
      Multiset.map (isHermitian_orthonormalJacobiMatrix μ n).eigenvalues Finset.univ.val := by
  rw [← charpoly_orthonormalJacobiMatrix hμ,
    (isHermitian_orthonormalJacobiMatrix μ n).roots_charpoly_eq_eigenvalues,
    RCLike.ofReal_real_eq_id, Function.id_comp]

/-- **The zeros are the sorted eigenvalues of the Jacobi matrix** (Gautschi, Theorem 1.31). For an
orthogonality measure, the `i`-th smallest zero of `monic μ n` is the `i`-th smallest eigenvalue
of the symmetric Jacobi matrix `orthonormalJacobiMatrix μ n`: `Matrix.IsHermitian.eigenvalues₀`
lists the eigenvalues in decreasing order, so this is its entry of index `n - 1 - i`. -/
theorem zeros_eq_eigenvalues₀ (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (i : Fin n) :
    zeros μ n i = (isHermitian_orthonormalJacobiMatrix μ n).eigenvalues₀
      (Fin.cast (Fintype.card_fin n).symm i.rev) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
  set hJ := isHermitian_orthonormalJacobiMatrix μ (n + 1)
  set e : Fin (n + 1) → ℝ := fun j ↦ hJ.eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm j.rev)
  -- the eigenvalues are simple, since the entries `√β_{k+1}` above the diagonal do not vanish
  have hanti := hJ.eigenvalues₀_strictAnti_of_jacobiMatrix fun k _ ↦
    (Real.sqrt_pos.2 (beta_pos hμ k)).ne'
  have he_mono : StrictMono e := fun j k hjk ↦ hanti (by
    rw [Fin.lt_def] at hjk ⊢
    simp only [Fin.val_cast, Fin.val_rev]
    omega)
  -- each eigenvalue is a zero of `monic μ (n + 1) = ∏ k, (X - λ_k)`
  have hroot (j : Fin (n + 1)) : e j ∈ (monic μ (n + 1)).roots := by
    rw [mem_roots (monic_ne_zero μ _), IsRoot.def, ← charpoly_orthonormalJacobiMatrix hμ,
      hJ.charpoly_eq_prod_eigenvalues₀, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (Fin.cast (Fintype.card_fin _).symm j.rev))
      (by rw [eval_sub, eval_X, eval_C, RCLike.ofReal_real_eq_id, id_eq, sub_self])
  have hrange : Set.range e = Set.range (zeros μ (n + 1)) := by
    refine Set.eq_of_subset_of_ncard_le (fun x ⟨j, hj⟩ ↦ ?_) ?_ (Set.finite_range _)
    · exact hμ.mem_roots_monic_iff.1 (hj ▸ hroot j)
    · rw [Set.ncard_range_of_injective he_mono.injective,
        Set.ncard_range_of_injective (hμ.zeros_injective _)]
  rw [← (he_mono.range_inj_of_wellFoundedLT (hμ.zeros_strictMono _)).1 hrange]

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
  rw [← jacobiMatrix_orthonormal hμ]
  refine (orthonormal_spec hμ).1.hasEigenvector_jacobiMatrix hμ ?_
  rw [IsRoot.def, orthonormal_def, eval_mul, hμ.eval_monic_zeros, mul_zero]

end TauCeti.OrthogonalPolynomials
