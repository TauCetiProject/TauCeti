/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Moments
public import TauCeti.Analysis.OrthogonalPolynomials.Eigenvalues
public import TauCeti.LinearAlgebra.Matrix.Arnoldi
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov
import TauCeti.Analysis.Matrix.Spectrum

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

## Main results

* `Matrix.IsHermitian.lanczosVec_eq_aeval_orthonormal_mulVec`: `q_j = orthonormal μ j (A) b`.
* `Matrix.IsHermitian.aeval_monic_mulVec_eq_smul_lanczosVec`: `monic μ j (A) b = √h_j q_j`, with
  `h_j` the squared norm of `monic μ j`.
* `Matrix.IsHermitian.mulVec_lanczosVec`: the Lanczos relation
  `A q_j = √β_(j+1) q_(j+1) + α_j q_j + √β_j q_(j−1)`, for every `j`.
* `Matrix.IsHermitian.lanczosMatrix_eq_map_orthonormalJacobiMatrix`: `T_k` is the Jacobi matrix
  `orthonormalJacobiMatrix μ k` of `μ`, cast to the scalars, for every `k`.
* `Matrix.IsHermitian.charpoly_lanczosMatrix`: for `k ≤ g`, the characteristic polynomial of
  `T_k` is `monic μ k`.
* `Matrix.IsHermitian.isHermitian_lanczosMatrix`, `Matrix.IsHermitian.eigenvalues₀_lanczosMatrix`:
  `T_k` is Hermitian and its sorted eigenvalues are those of `orthonormalJacobiMatrix μ k`.
* `Matrix.IsHermitian.zeros_vectorSpectralMeasure_eq_eigenvalues₀_rev`: for `k ≤ g`, the zeros
  `zeros μ k` (the Ritz values) are the eigenvalues of `T_k` in increasing order.
* `Matrix.IsHermitian.mem_range_eigenvalues_lanczosMatrix_iff`: for `k ≤ g`, the eigenvalues of
  `T_k` are the roots of `monic μ k`.
* `Matrix.IsHermitian.eigenvalues₀_lanczosMatrix_strictAnti`: for `k ≤ g`, the Ritz values are
  simple.
* `Matrix.IsHermitian.exists_lt_and_exists_gt_of_eigenvalues_lanczosMatrix`: for `k < g`, every
  Ritz value lies strictly between two points of the support of `μ`.
* `Matrix.IsHermitian.range_eigenvalues_lanczosMatrix_eq_support`: at `k = g`, the Ritz values
  are the points of the support of `μ`.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §6.6.2, p. 195.
* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, (2.4)–(2.5), pp. 480–482.
* M. R. Hestenes, E. Stiefel, *Methods of conjugate gradients for solving linear systems*, J. Res.
  Nat. Bur. Standards 49 (1952), 409–436, §14, pp. 427–429.
-/

public section

open InnerProductSpace MeasureTheory Polynomial TauCeti.OrthogonalPolynomials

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

/-! ### Ritz values -/

/-- For Hermitian `A`, the Lanczos matrix `T_k = Q_kᴴ A Q_k` is Hermitian, for every `k`. -/
theorem isHermitian_lanczosMatrix (hA : A.IsHermitian) (b : ι → 𝕜) (k : ℕ) :
    (lanczosMatrix A b k).IsHermitian :=
  lanczosMatrix_eq A b k ▸ isHermitian_conjTranspose_mul_mul _ hA

/-- The sorted eigenvalues of the Lanczos matrix `T_k` equal those of the symmetric Jacobi
matrix of the scalar spectral measure of `A` at `b`, for every `k`. -/
theorem eigenvalues₀_lanczosMatrix (hA : A.IsHermitian) (b : ι → 𝕜) (k : ℕ) :
    (hA.isHermitian_lanczosMatrix b k).eigenvalues₀ =
      (isHermitian_orthonormalJacobiMatrix (hA.vectorSpectralMeasure b) k).eigenvalues₀ := by
  have hT := hA.lanczosMatrix_eq_map_orthonormalJacobiMatrix b k
  have hJ' : ((orthonormalJacobiMatrix (hA.vectorSpectralMeasure b) k).map
      (algebraMap ℝ 𝕜)).IsHermitian := hT ▸ hA.isHermitian_lanczosMatrix b k
  exact ((hA.isHermitian_lanczosMatrix b k).eigenvalues₀_congr hT hJ').trans
    ((isHermitian_orthonormalJacobiMatrix _ k).eigenvalues₀_map_algebraMap hJ')

/-- **The Ritz values are the eigenvalues of the Lanczos matrix.** For a Hermitian matrix `A`,
the scalar spectral measure `μ` of `A` at `b`, and `k` at most the grade `|supp μ|` of `b`, the
`i`-th smallest zero of `monic μ k` is the `i`-th smallest eigenvalue of the Lanczos matrix `T_k`
(the entry `k - 1 - i` of its decreasing enumeration `eigenvalues₀`). -/
theorem zeros_vectorSpectralMeasure_eq_eigenvalues₀_rev (hA : A.IsHermitian) (b : ι → 𝕜)
    {k : ℕ} (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) (i : Fin k) :
    zeros (hA.vectorSpectralMeasure b) k i =
      (hA.isHermitian_lanczosMatrix b k).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm i.rev) := by
  rw [hA.eigenvalues₀_lanczosMatrix b k]
  refine zeros_eq_eigenvalues₀_rev_of_le_encard
    (fun _ ↦ hA.integrable_vectorSpectralMeasure b _) ?_ i
  rw [← (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq]
  exact_mod_cast hk

/-- **The Ritz values are the roots of `monic μ k`.** For `k` at most the grade `|supp μ|` of
`b`, a real number is an eigenvalue of the Lanczos matrix `T_k` if and only if it is a root of
`monic μ k`. -/
theorem mem_range_eigenvalues_lanczosMatrix_iff (hA : A.IsHermitian) (b : ι → 𝕜) {k : ℕ}
    (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) {t : ℝ} :
    t ∈ Set.range (hA.isHermitian_lanczosMatrix b k).eigenvalues ↔
      t ∈ (monic (hA.vectorSpectralMeasure b) k).roots := by
  have hroots : ((t : 𝕜) ∈ (lanczosMatrix A b k).charpoly.roots) ↔
      t ∈ Set.range (hA.isHermitian_lanczosMatrix b k).eigenvalues := by
    rw [(hA.isHermitian_lanczosMatrix b k).roots_charpoly_eq_eigenvalues]
    simp [RCLike.ofReal_injective.eq_iff, eq_comm]
  rw [← hroots, hA.charpoly_lanczosMatrix b hk,
    mem_roots ((monic_monic _ k).map (algebraMap ℝ 𝕜)).ne_zero, mem_roots (monic_ne_zero _ k),
    IsRoot.def, IsRoot.def, ← RCLike.algebraMap_eq_ofReal, eval_map_apply,
    map_eq_zero_iff _ (algebraMap ℝ 𝕜).injective]

/-- **The Ritz values are simple.** For `k` at most the grade `|supp μ|` of `b`, the sorted
eigenvalues of the Lanczos matrix `T_k` are strictly decreasing, so `T_k` has `k` distinct real
eigenvalues. -/
theorem eigenvalues₀_lanczosMatrix_strictAnti (hA : A.IsHermitian) (b : ι → 𝕜) {k : ℕ}
    (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) :
    StrictAnti (hA.isHermitian_lanczosMatrix b k).eigenvalues₀ := by
  have hk' : (k : ℕ∞) ≤ (hA.vectorSpectralMeasure b).support.encard := by
    rw [← (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq]
    exact_mod_cast hk
  have heq (i : Fin (Fintype.card (Fin k))) :
      (hA.isHermitian_lanczosMatrix b k).eigenvalues₀ i =
        zeros (hA.vectorSpectralMeasure b) k (Fin.cast (Fintype.card_fin k) i).rev := by
    simpa using (hA.zeros_vectorSpectralMeasure_eq_eigenvalues₀_rev b hk
      (Fin.cast (Fintype.card_fin k) i).rev).symm
  intro i j hij
  rw [heq i, heq j]
  exact zeros_strictMono_of_le_encard (fun _ ↦ hA.integrable_vectorSpectralMeasure b _) hk'
    (by simpa [Fin.lt_def] using Fin.rev_lt_rev.2 hij)

/-- **Location of the Ritz values.** Below the grade, `k < |supp μ|`, every eigenvalue of the
Lanczos matrix `T_k` lies strictly between two points of the support of the scalar spectral
measure of `A` at `b`. -/
theorem exists_lt_and_exists_gt_of_eigenvalues_lanczosMatrix (hA : A.IsHermitian) (b : ι → 𝕜)
    {k : ℕ} (hk : k < (hA.vectorSpectralMeasure b).support.ncard) (i : Fin k) :
    (∃ s ∈ (hA.vectorSpectralMeasure b).support,
        s < (hA.isHermitian_lanczosMatrix b k).eigenvalues i) ∧
      ∃ s ∈ (hA.vectorSpectralMeasure b).support,
        (hA.isHermitian_lanczosMatrix b k).eigenvalues i < s := by
  have hlt : (k : ℕ∞) < (hA.vectorSpectralMeasure b).support.encard := by
    rw [← (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq]
    exact_mod_cast hk
  exact exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard
    (fun _ ↦ hA.integrable_vectorSpectralMeasure b _)
    (S := (hA.vectorSpectralMeasure b).support) Measure.support_mem_ae hlt
    ((hA.mem_range_eigenvalues_lanczosMatrix_iff b hk.le).1 (Set.mem_range_self i))

/-- **The Ritz values at the grade.** At `k = |supp μ|`, the eigenvalues of the Lanczos matrix
`T_k` are precisely the points of the support of the scalar spectral measure of `A` at `b`. -/
theorem range_eigenvalues_lanczosMatrix_eq_support (hA : A.IsHermitian) (b : ι → 𝕜) :
    Set.range (hA.isHermitian_lanczosMatrix b
      (hA.vectorSpectralMeasure b).support.ncard).eigenvalues =
      (hA.vectorSpectralMeasure b).support := by
  ext t
  rw [hA.mem_range_eigenvalues_lanczosMatrix_iff b le_rfl]
  exact mem_roots_monic_iff_mem_support (fun _ ↦ hA.integrable_vectorSpectralMeasure b _)
    (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq.symm

end Matrix.IsHermitian
