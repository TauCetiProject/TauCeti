/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Moments
public import TauCeti.Analysis.OrthogonalPolynomials.Eigenvalues
public import TauCeti.LinearAlgebra.Matrix.Arnoldi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Lanczos is the Stieltjes procedure of the spectral measure

Let `A` be a Hermitian matrix, `b` a vector, `μ = hA.vectorSpectralMeasure b` the scalar spectral
measure of `A` at `b` and `g = |supp μ|` its number of atoms, the grade of `b`
(`Matrix.IsHermitian.finrank_krylov_card`). The Lanczos vectors `q_j = lanczosVec A b j` are the
Gram–Schmidt orthonormalization of `b, A b, A² b, …`, and the Lanczos matrix
`T_k = lanczosMatrix A b k` is `(q_i* A q_j)_(i,j<k)`.

By the moment identity `(p(A) b)* (q(A) b) = ⟨p, q⟩_μ`
(`Matrix.IsHermitian.pairing_vectorSpectralMeasure`), the map `p ↦ p(A) b` is an isometry from the
real polynomials with the pairing of `μ` to the vectors, and it carries the monomials `xʲ` to the
Krylov vectors `Aʲ b`. Gram–Schmidt commutes with it
(`TauCeti.OrthogonalPolynomials.map_orthonormal_eq_gramSchmidtNormed`), so the Lanczos vectors are
the orthonormal polynomials of `μ` applied to `b`. This holds for every `j`, past the grade
included, where both sides are `0`.

A polynomial vanishing on the support of `μ` annihilates `b`, so the three-term recurrence of the
orthonormal polynomials on the support of the finitely supported measure `μ`
(`TauCeti.OrthogonalPolynomials.eval_X_mul_orthonormal_of_mem_support`) becomes the Lanczos
relation `A q_j = √β_(j+1) q_(j+1) + α_j q_j + √β_j q_(j−1)`, and the Lanczos matrix is the
symmetric Jacobi matrix of `μ`; for `k ≤ g` its characteristic polynomial is `monic μ k`. The
recurrence coefficients satisfy `β_(i+1) > 0` for `i + 1 < g` and `β_g = 0`
(`TauCeti.OrthogonalPolynomials.beta_pos_of_lt_encard`,
`TauCeti.OrthogonalPolynomials.beta_eq_zero_of_encard_le`): Lanczos is not defined by its
recurrence, which would divide by `β_g = 0`; the recurrence is a theorem.

The eigenvalues of `T_k`, the Ritz values, are therefore the zeros of `monic μ k`. For `k ≤ g`
they are `k` distinct reals (`TauCeti.OrthogonalPolynomials.zeros_spec_of_le_encard`, the zeros of
the orthogonal polynomials of a measure with at least `k` atoms); for `k < g` each lies strictly
between the least and the greatest atom of `μ`; at `k = g` they are the atoms themselves
(`TauCeti.OrthogonalPolynomials.mem_roots_monic_iff_mem_support`).

## Main results

* `Matrix.IsHermitian.lanczosVec_eq_aeval_orthonormal_mulVec`: `q_j = orthonormal μ j (A) b`.
* `Matrix.IsHermitian.aeval_monic_mulVec_eq_smul_lanczosVec`: `monic μ j (A) b = √h_j q_j`, with
  `h_j` the squared norm of `monic μ j`.
* `Matrix.IsHermitian.mulVec_lanczosVec`: the Lanczos relation
  `A q_j = √β_(j+1) q_(j+1) + α_j q_j + √β_j q_(j−1)`, for every `j`.
* `Matrix.IsHermitian.lanczosMatrix_eq_map_orthonormalJacobiMatrix`: `T_k` is the Jacobi matrix
  `orthonormalJacobiMatrix μ k` of `μ`, cast to the scalars, for every `k`.
* `Matrix.IsHermitian.arnoldiMatrix_mulVec_last`: the last coordinate of the extended action.
* `Matrix.IsHermitian.mulVec_arnoldiBasis_sub`: for any coefficient vector, the defect of the
  compressed action is a multiple of the next Lanczos vector.
* `Matrix.IsHermitian.charpoly_lanczosMatrix`: for `k ≤ g`, the characteristic polynomial of
  `T_k` is `monic μ k`.
* `Matrix.IsHermitian.roots_charpoly_lanczosMatrix`: for `k ≤ g`, the eigenvalues of `T_k`,
  counted with multiplicity, are the strictly increasing zeros `zeros μ k` of `monic μ k`.
* `Matrix.IsHermitian.zeros_vectorSpectralMeasure_mem_Ioo`: for `k < g`, every Ritz value lies
  strictly between the least and the greatest point of the support of `μ`.
* `Matrix.PosDef.eval_zero_monic_vectorSpectralMeasure_ne_zero`: for positive definite `A` and
  `k ≤ g`, `monic μ k` does not vanish at `0`.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §6.6.2, p. 195.
* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, (2.4)–(2.5), pp. 480–482.
* M. R. Hestenes, E. Stiefel, *Methods of conjugate gradients for solving linear systems*, J. Res.
  Nat. Bur. Standards 49 (1952), 409–436, §14, pp. 427–429.
-/

public section

open InnerProductSpace MeasureTheory Polynomial TauCeti.OrthogonalPolynomials
open scoped ComplexOrder

namespace Matrix.IsHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- The Euclidean norm of `p(A) b` is the square root of `⟨p, p⟩_μ`. -/
private theorem norm_toLp_aeval_mulVec (hA : A.IsHermitian) (b : ι → 𝕜) (p : ℝ[X]) :
    ‖WithLp.toLp 2 (aeval A p *ᵥ b)‖ = √(pairing (hA.vectorSpectralMeasure b) p p) := by
  rw [← hA.norm_sq_aeval_mulVec, Real.sqrt_sq (norm_nonneg _)]

/-- **The Lanczos vectors are the orthonormal polynomials of the spectral measure** applied to
`b`: `q_j = orthonormal μ j (A) b` for every `j`, with `μ` the scalar spectral measure of `A` at
`b`. Past the grade of `b` both sides are `0`. Gram–Schmidt commutes with the isometry
`p ↦ p(A) b` (`TauCeti.OrthogonalPolynomials.map_orthonormal_eq_gramSchmidtNormed`), which
carries `xⁱ` to `Aⁱ b`. -/
theorem lanczosVec_eq_aeval_orthonormal_mulVec (hA : A.IsHermitian) (b : ι → 𝕜) (j : ℕ) :
    lanczosVec A b j = aeval A (orthonormal (hA.vectorSpectralMeasure b) j) *ᵥ b := by
  -- `p ↦ p(A) b`, with values in the Euclidean space
  let Φ : ℝ[X] →ₗ[ℝ] EuclideanSpace 𝕜 ι :=
    (WithLp.linearEquiv 2 ℝ (ι → 𝕜)).symm.toLinearMap ∘ₗ aevalMulVecLin ℝ A b
  have hΦ (p : ℝ[X]) : Φ p = WithLp.toLp 2 (aeval A p *ᵥ b) := by simp [Φ]
  have h := map_orthonormal_eq_gramSchmidtNormed (𝕜 := 𝕜) (μ := hA.vectorSpectralMeasure b) Φ
    (fun p q ↦ by
      rw [hΦ, hΦ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
        hA.pairing_vectorSpectralMeasure]) j
  simp only [hΦ, aeval_X_pow] at h
  rw [lanczosVec_def, ← h, WithLp.ofLp_toLp]

/-- `monic μ j (A) b = √h_j q_j`, where `h_j` is the squared norm of `monic μ j` for the scalar
spectral measure `μ` of `A` at `b`. -/
theorem aeval_monic_mulVec_eq_smul_lanczosVec (hA : A.IsHermitian) (b : ι → 𝕜) (j : ℕ) :
    aeval A (monic (hA.vectorSpectralMeasure b) j) *ᵥ b =
      √(normSq (hA.vectorSpectralMeasure b) (monic (hA.vectorSpectralMeasure b)) j) •
        lanczosVec A b j := by
  rw [hA.lanczosVec_eq_aeval_orthonormal_mulVec b, orthonormal_def, aeval_C_mul_mulVec, smul_smul]
  rcases eq_or_ne (√(normSq (hA.vectorSpectralMeasure b) (monic (hA.vectorSpectralMeasure b)) j))
    0 with h | h
  · -- if `h_j = 0`, then `‖monic μ j (A) b‖² = h_j = 0`
    rw [h, zero_mul, zero_smul, ← WithLp.toLp_eq_zero 2, ← norm_eq_zero,
      hA.norm_toLp_aeval_mulVec b, ← normSq_def, h]
  · rw [mul_inv_cancel₀ h, one_smul]

/-- **The Lanczos relation.** For a Hermitian matrix `A` and the scalar spectral measure `μ` of
`A` at `b`, the Lanczos vectors satisfy `A q_j = √β_(j+1) q_(j+1) + α_j q_j + √β_j q_(j−1)` for
every `j`, with the recurrence coefficients `α`, `β` of `μ`. At `j = 0` the last term is `0`, as
`β_0 = 0`; from the grade of `b` on both sides are `0`. The orthonormal polynomials satisfy this
recurrence on the support of `μ`
(`TauCeti.OrthogonalPolynomials.eval_X_mul_orthonormal_of_mem_support`), and a polynomial
vanishing there annihilates `b`. -/
theorem mulVec_lanczosVec (hA : A.IsHermitian) (b : ι → 𝕜) (j : ℕ) :
    A *ᵥ lanczosVec A b j =
      √(beta (hA.vectorSpectralMeasure b) (j + 1)) • lanczosVec A b (j + 1) +
        alpha (hA.vectorSpectralMeasure b) j • lanczosVec A b j +
        √(beta (hA.vectorSpectralMeasure b) j) • lanczosVec A b (j - 1) := by
  set μ := hA.vectorSpectralMeasure b
  have hint (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) μ := hA.integrable_vectorSpectralMeasure b _
  -- the difference of the two sides of the recurrence vanishes on the support, so annihilates `b`
  have h := (hA.aeval_mulVec_eq_zero_iff b (p := X * orthonormal μ j -
      (C √(beta μ (j + 1)) * orthonormal μ (j + 1) + C (alpha μ j) * orthonormal μ j +
        C √(beta μ j) * orthonormal μ (j - 1)))).2 fun t ht ↦ by
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval, eval_sub,
      eval_X_mul_orthonormal_of_mem_support hint j ht, sub_self, map_zero]
  rw [map_sub, sub_mulVec, sub_eq_zero, map_mul, aeval_X, ← mulVec_mulVec, map_add, map_add,
    add_mulVec, add_mulVec, aeval_C_mul_mulVec, aeval_C_mul_mulVec, aeval_C_mul_mulVec] at h
  simp only [hA.lanczosVec_eq_aeval_orthonormal_mulVec b]
  exact h

/-- For `i` below the grade, `q_i* q_l = δ_il`. -/
private theorem star_lanczosVec_dotProduct_lanczosVec (hA : A.IsHermitian) (b : ι → 𝕜) {i : ℕ}
    (hi : i < (hA.vectorSpectralMeasure b).support.ncard) (l : ℕ) :
    star (lanczosVec A b i) ⬝ᵥ lanczosVec A b l = if i = l then 1 else 0 := by
  split_ifs with h
  · subst h
    exact star_lanczosVec_dotProduct_self
      (lanczosVec_ne_zero_iff.2 (by rwa [hA.finrank_krylov_card]))
  · exact star_lanczosVec_dotProduct_lanczosVec_of_ne h

/-- **The Lanczos matrix is the Jacobi matrix of the spectral measure.** For a Hermitian matrix
`A` and the scalar spectral measure `μ` of `A` at `b`, the Lanczos matrix
`T_k = (q_i* A q_j)_(i,j<k)` is the symmetric Jacobi matrix of `μ`, with `α_0, …, α_(k−1)` on the
diagonal and `√β_1, …, √β_(k−1)` beside it, cast to the scalars. This holds for every `k`: past
the grade `g = |supp μ|` of `b` the rows of `T_k` vanish, and so do the junk coefficients
`α_i`, `β_i` and `β_(i+1)`, `i ≥ g`. -/
theorem lanczosMatrix_eq_map_orthonormalJacobiMatrix (hA : A.IsHermitian) (b : ι → 𝕜) (k : ℕ) :
    lanczosMatrix A b k =
      (orthonormalJacobiMatrix (hA.vectorSpectralMeasure b) k).map (algebraMap ℝ 𝕜) := by
  ext ⟨i, -⟩ ⟨j, -⟩
  rw [lanczosMatrix_apply, map_apply, orthonormalJacobiMatrix_def, TauCeti.jacobiMatrix_apply]
  by_cases hi : i < (hA.vectorSpectralMeasure b).support.ncard
  · rw [hA.mulVec_lanczosVec b, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, star_lanczosVec_dotProduct_lanczosVec hA b hi,
      star_lanczosVec_dotProduct_lanczosVec hA b hi, star_lanczosVec_dotProduct_lanczosVec hA b hi]
    simp only [RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul]
    rcases (show j = i ∨ j = i + 1 ∨ i = j + 1 ∨ i + 1 < j ∨ j + 1 < i by omega) with
      rfl | rfl | rfl | hfar | hfar
    · rcases j with _ | j <;> simp
    · simp [show i ≠ i + 1 + 1 by omega]
    · simp [show j + 1 ≠ j - 1 by omega, show j ≠ j + 1 + 1 by omega]
    all_goals simp [show i ≠ j + 1 by omega, show i ≠ j by omega, show i ≠ j - 1 by omega,
        show j ≠ i by omega, show j ≠ i + 1 by omega]
  · -- past the grade, `q_i = 0` and the coefficients in row `i` of the Jacobi matrix vanish
    have hint (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) (hA.vectorSpectralMeasure b) :=
      hA.integrable_vectorSpectralMeasure b _
    have hg : (hA.vectorSpectralMeasure b).support.encard ≤ i := by
      rw [← (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq]
      exact_mod_cast not_lt.1 hi
    have hg' : (hA.vectorSpectralMeasure b).support.encard ≤ (i + 1 : ℕ) :=
      hg.trans (Nat.cast_le.2 i.le_succ)
    rw [lanczosVec_eq_zero_iff.2 (by rw [hA.finrank_krylov_card]; exact not_lt.1 hi), star_zero,
      zero_dotProduct, alpha_eq_zero_of_encard_le hint hg, beta_eq_zero_of_encard_le hint hg,
      beta_eq_zero_of_encard_le hint hg']
    simp

/-- The last row of the extended Lanczos matrix has just one possible nonzero entry,
the square root of the next recurrence coefficient. -/
theorem arnoldiMatrix_mulVec_last {k : ℕ} (hA : A.IsHermitian) (b : ι → 𝕜)
    (s : Fin (k + 1) → 𝕜) :
    (arnoldiMatrix A b (k + 1) *ᵥ s) (Fin.last (k + 1)) =
      (↑(√(beta (hA.vectorSpectralMeasure b) (k + 1))) : 𝕜) * s (Fin.last k) := by
  have hrow (j : Fin (k + 1)) (hj : j < Fin.last k) :
      arnoldiMatrix A b (k + 1) (Fin.last (k + 1)) j = 0 := by
    simp only [Fin.lt_def, Fin.val_last] at hj
    exact arnoldiMatrix_apply_eq_zero_of_succ_lt (Nat.succ_lt_succ hj)
  have he : arnoldiMatrix A b (k + 1) (Fin.last (k + 1)) (Fin.last k) =
      lanczosMatrix A b (k + 2) (Fin.last (k + 1)) (Fin.last k).castSucc := by
    rw [arnoldiMatrix_apply, lanczosMatrix_apply, Fin.val_castSucc]
  rw [mulVec_apply_eq_mul_of_eq_zero_of_lt (v := s) (b := Fin.last k) hrow
    (fun j hj ↦ (not_lt_of_ge (Fin.le_last j) hj).elim), he,
    hA.lanczosMatrix_eq_map_orthonormalJacobiMatrix, map_apply, orthonormalJacobiMatrix_def,
    TauCeti.jacobiMatrix_apply_subdiag _ _ _ (i := Fin.last (k + 1))
      (j := (Fin.last k).castSucc) (by simp only [Fin.val_last, Fin.val_castSucc]),
    Fin.val_last, RCLike.algebraMap_eq_ofReal]

/-- **Lanczos residual identity.** The defect of the compressed action has only one
component, along the next vector. No independence assumption on the Krylov sequence
is needed. -/
theorem mulVec_arnoldiBasis_sub {k : ℕ} (hA : A.IsHermitian) (b : ι → 𝕜)
    (s : Fin (k + 1) → 𝕜) :
    A *ᵥ (arnoldiBasis A b (k + 1) *ᵥ s) -
        arnoldiBasis A b (k + 1) *ᵥ (lanczosMatrix A b (k + 1) *ᵥ s) =
      ((↑(√(beta (hA.vectorSpectralMeasure b) (k + 1))) : 𝕜) * s (Fin.last k)) •
        lanczosVec A b (k + 1) := by
  have ht (j : Fin (k + 1)) : (arnoldiMatrix A b (k + 1) *ᵥ s) j.castSucc =
      (lanczosMatrix A b (k + 1) *ᵥ s) j := by
    simp only [mulVec, dotProduct, arnoldiMatrix_castSucc]
  rw [mulVec_mulVec, mul_arnoldiBasis, ← mulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc, hA.arnoldiMatrix_mulVec_last]
  simp only [ht, arnoldiBasis_apply, Fin.val_castSucc, Fin.val_last]
  rw [mulVec, dotProduct]
  simp only [arnoldiBasis_apply, add_sub_cancel_left, mul_comm]

/-- **The characteristic polynomial of the Lanczos matrix.** For a Hermitian matrix `A`, the
scalar spectral measure `μ` of `A` at `b` and `k` at most the grade `|supp μ|` of `b`, the
characteristic polynomial of the Lanczos matrix `T_k` is the monic orthogonal polynomial
`monic μ k`, cast to the scalars. -/
theorem charpoly_lanczosMatrix (hA : A.IsHermitian) (b : ι → 𝕜) {k : ℕ}
    (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) :
    (lanczosMatrix A b k).charpoly =
      (monic (hA.vectorSpectralMeasure b) k).map (algebraMap ℝ 𝕜) := by
  rw [hA.lanczosMatrix_eq_map_orthonormalJacobiMatrix b k, charpoly_map,
    charpoly_orthonormalJacobiMatrix_of_le_encard
      (fun n ↦ hA.integrable_vectorSpectralMeasure b _)]
  rw [← (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq]
  exact_mod_cast hk

/-- **The Ritz values.** For a Hermitian matrix `A`, the scalar spectral measure `μ` of `A` at
`b` and `k` at most the grade `|supp μ|` of `b`, the eigenvalues of the Lanczos matrix `T_k`, the
roots of its characteristic polynomial counted with multiplicity, are the zeros
`zeros μ k 0 < ⋯ < zeros μ k (k − 1)` of `monic μ k`, cast to the scalars. In particular they are
real and simple. -/
theorem roots_charpoly_lanczosMatrix (hA : A.IsHermitian) (b : ι → 𝕜) {k : ℕ}
    (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) :
    (lanczosMatrix A b k).charpoly.roots =
      Finset.univ.val.map fun i ↦ (zeros (hA.vectorSpectralMeasure b) k i : 𝕜) := by
  have hk' : (k : ℕ∞) ≤ (hA.vectorSpectralMeasure b).support.encard := by
    rw [← (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq]
    exact_mod_cast hk
  rw [hA.charpoly_lanczosMatrix b hk,
    monic_eq_prod_zeros_of_le_encard (fun n ↦ hA.integrable_vectorSpectralMeasure b _) hk',
    Polynomial.map_prod]
  simp

/-- **The Ritz values lie strictly inside the hull of the support.** For a Hermitian matrix `A`,
the scalar spectral measure `μ` of `A` at `b` and `k` below the grade `|supp μ|` of `b`, every zero
of `monic μ k`, that is every eigenvalue of the Lanczos matrix `T_k`, lies strictly between the
least and the greatest point of the support of `μ`. This fails at `k = |supp μ|`, where the zeros
are the points of the support. -/
theorem zeros_vectorSpectralMeasure_mem_Ioo (hA : A.IsHermitian) (b : ι → 𝕜) {k : ℕ}
    (hk : k < (hA.vectorSpectralMeasure b).support.ncard) (i : Fin k) :
    zeros (hA.vectorSpectralMeasure b) k i ∈
      Set.Ioo (sInf (hA.vectorSpectralMeasure b).support)
        (sSup (hA.vectorSpectralMeasure b).support) := by
  have hfin := hA.finite_support_vectorSpectralMeasure b
  refine zeros_mem_Ioo_of_lt_encard (fun n ↦ hA.integrable_vectorSpectralMeasure b _) ?_
    (by rw [← hfin.cast_ncard_eq]; exact_mod_cast hk) i
  filter_upwards [Measure.support_mem_ae] with x hx
  exact ⟨csInf_le hfin.bddBelow hx, le_csSup hfin.bddAbove hx⟩

end Matrix.IsHermitian

/-- For positive definite `A`, the scalar spectral measure `μ` of `A` at `b` and `k` at most the
grade `|supp μ|` of `b`, the monic orthogonal polynomial `monic μ k` does not vanish at `0`: it is
the characteristic polynomial of the positive definite Lanczos matrix `T_k`. -/
theorem Matrix.PosDef.eval_zero_monic_vectorSpectralMeasure_ne_zero {ι 𝕜 : Type*} [Fintype ι]
    [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosDef) (b : ι → 𝕜) {k : ℕ}
    (hk : k ≤ (hA.isHermitian.vectorSpectralMeasure b).support.ncard) :
    (monic (hA.isHermitian.vectorSpectralMeasure b) k).eval 0 ≠ 0 := fun h ↦ by
  have hT := hA.lanczosMatrix ((hA.isHermitian.finrank_krylov b k).trans (min_eq_left hk))
  refine spectrum.zero_notMem 𝕜 hT.isUnit (Matrix.mem_spectrum_iff_isRoot_charpoly.2 ?_)
  rw [hA.isHermitian.charpoly_lanczosMatrix b hk, IsRoot.def, eval_zero_map, h, map_zero]
