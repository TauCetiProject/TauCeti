/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Moments
public import TauCeti.Analysis.OrthogonalPolynomials.Eigenvalues
public import TauCeti.LinearAlgebra.Matrix.Arnoldi
import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov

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
Krylov vectors `Aʲ b`. Gram–Schmidt commutes with it, so the Gram–Schmidt vectors of the Krylov
sequence are `monic μ j (A) b`, and the Lanczos vectors are the orthonormal polynomials of `μ`
applied to `b`. This holds for every `j`, past the grade included, where both sides are `0`.

The three-term recurrence of the orthogonal polynomials of the finitely supported measure `μ`
(`TauCeti.OrthogonalPolynomials.monic_succ_of_lt_encard`) then becomes the Lanczos relation
`A q_j = √β_(j+1) q_(j+1) + α_j q_j + √β_j q_(j−1)`, and the Lanczos matrix is the symmetric
Jacobi matrix of `μ`; for `k ≤ g` its characteristic polynomial is `monic μ k`. The recurrence
coefficients satisfy `β_(i+1) > 0` for `i + 1 < g` and `β_g = 0`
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

/-- A real constant factor of a polynomial comes out of `p ↦ p(A) b` as a real scalar. -/
private theorem aeval_C_mul_mulVec (c : ℝ) (p : ℝ[X]) (b : ι → 𝕜) :
    aeval A (C c * p) *ᵥ b = c • (aeval A p *ᵥ b) := by
  rw [map_mul, aeval_C, ← Algebra.smul_def, smul_mulVec]

/-- The Euclidean norm of `p(A) b` is the square root of `⟨p, p⟩_μ`. -/
private theorem norm_toLp_aeval_mulVec (hA : A.IsHermitian) (b : ι → 𝕜) (p : ℝ[X]) :
    ‖WithLp.toLp 2 (aeval A p *ᵥ b)‖ = √(pairing (hA.vectorSpectralMeasure b) p p) := by
  rw [← hA.norm_sq_aeval_mulVec, Real.sqrt_sq (norm_nonneg _)]

/-- **The Gram–Schmidt coefficient under the isometry `p ↦ p(A) b`.** By the moment identity,
the coefficient `⟪p(A) b, Aⁿ b⟫ / ‖p(A) b‖²` of Gram–Schmidt is the real ratio
`⟨p, xⁿ⟩_μ / ⟨p, p⟩_μ`. -/
private theorem inner_div_norm_sq_toLp_aeval_mulVec (hA : A.IsHermitian) (b : ι → 𝕜) (p : ℝ[X])
    (n : ℕ) :
    inner 𝕜 (WithLp.toLp 2 (aeval A p *ᵥ b) : EuclideanSpace 𝕜 ι) (WithLp.toLp 2 ((A ^ n) *ᵥ b)) /
        (‖WithLp.toLp 2 (aeval A p *ᵥ b)‖ : 𝕜) ^ 2 =
      ((pairing (hA.vectorSpectralMeasure b) p (X ^ n) /
        pairing (hA.vectorSpectralMeasure b) p p : ℝ) : 𝕜) := by
  have h := hA.pairing_vectorSpectralMeasure b p (X ^ n)
  rw [aeval_X_pow] at h
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, ← h, ← hA.norm_sq_aeval_mulVec]
  push_cast
  rfl

/-- **Gram–Schmidt commutes with the isometry `p ↦ p(A) b`.** The `n`-th Gram–Schmidt vector of
the Krylov sequence `b, A b, A² b, …` is `monic μ n (A) b`. -/
private theorem gramSchmidt_pow_mulVec (hA : A.IsHermitian) (b : ι → 𝕜) (n : ℕ) :
    gramSchmidt 𝕜 (fun i : ℕ ↦ (WithLp.toLp 2 ((A ^ i) *ᵥ b) : EuclideanSpace 𝕜 ι)) n =
      WithLp.toLp 2 (aeval A (monic (hA.vectorSpectralMeasure b) n) *ᵥ b) := by
  set μ := hA.vectorSpectralMeasure b
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := gramSchmidt_def'' 𝕜
      (fun i : ℕ ↦ (WithLp.toLp 2 ((A ^ i) *ᵥ b) : EuclideanSpace 𝕜 ι)) n
    rw [eq_sub_of_add_eq h.symm, monic_def μ n, map_sub, sub_mulVec, map_sum, sum_mulVec,
      aeval_X_pow, WithLp.toLp_sub, WithLp.toLp_sum, Nat.Iio_eq_range, Finset.sum_range]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    -- the Gram–Schmidt coefficient is the real coefficient of `monic μ n`
    rw [ih k k.isLt, hA.inner_div_norm_sq_toLp_aeval_mulVec, pairing_comm, smul_eq_C_mul,
      aeval_C_mul_mulVec]
    simp [μ, RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- **The Lanczos vectors are the orthonormal polynomials of the spectral measure** applied to
`b`: `q_j = orthonormal μ j (A) b` for every `j`, with `μ` the scalar spectral measure of `A` at
`b`. Past the grade of `b` both sides are `0`. -/
theorem lanczosVec_eq_aeval_orthonormal_mulVec (hA : A.IsHermitian) (b : ι → 𝕜) (j : ℕ) :
    lanczosVec A b j = aeval A (orthonormal (hA.vectorSpectralMeasure b) j) *ᵥ b := by
  rw [lanczosVec_def, gramSchmidtNormed, hA.gramSchmidt_pow_mulVec, hA.norm_toLp_aeval_mulVec,
    orthonormal_def, aeval_C_mul_mulVec]
  simp [normSq_def, RCLike.real_smul_eq_coe_smul (K := 𝕜)]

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

/-- The coefficient of `q_(j−1)` in the Lanczos relation: for `j` below the size of the support
of a measure with finite moments, `β_j √h_(j−1) / √h_j = √β_j`, where `h_i` is the squared norm of
`monic μ i`. -/
private theorem inv_sqrt_mul_beta_mul_sqrt {μ : Measure ℝ}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) {j : ℕ}
    (hj : (j : ℕ∞) < μ.support.encard) :
    (√(normSq μ (monic μ) j))⁻¹ * (beta μ j * √(normSq μ (monic μ) (j - 1))) = √(beta μ j) := by
  rcases j with _ | i
  · simp
  have hpos : 0 < normSq μ (monic μ) i :=
    (normSq_monic_pos_iff hint).2 ((Nat.cast_le.2 i.le_succ).trans_lt hj)
  rw [beta_succ, Nat.add_sub_cancel]
  -- with `h_(i+1) = s²` and `h_i = t²`, this is `s⁻¹ (s²/t²) t = s/t`
  obtain ⟨s, hs0, hs⟩ : ∃ s, 0 ≤ s ∧ normSq μ (monic μ) (i + 1) = s ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (normSq_nonneg _ _ _)).symm⟩
  obtain ⟨t, ht0, ht⟩ : ∃ t, 0 < t ∧ normSq μ (monic μ) i = t ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hpos, (Real.sq_sqrt hpos.le).symm⟩
  rw [hs, ht, ← div_pow, Real.sqrt_sq hs0, Real.sqrt_sq ht0.le,
    Real.sqrt_sq (div_nonneg hs0 ht0.le)]
  rcases hs0.eq_or_lt with rfl | hs0
  · simp
  field_simp

/-- **The Lanczos relation.** For a Hermitian matrix `A` and the scalar spectral measure `μ` of
`A` at `b`, the Lanczos vectors satisfy `A q_j = √β_(j+1) q_(j+1) + α_j q_j + √β_j q_(j−1)` for
every `j`, with the recurrence coefficients `α`, `β` of `μ`. At `j = 0` the last term is `0`, as
`β_0 = 0`; from the grade of `b` on both sides are `0`. -/
theorem mulVec_lanczosVec (hA : A.IsHermitian) (b : ι → 𝕜) (j : ℕ) :
    A *ᵥ lanczosVec A b j =
      √(beta (hA.vectorSpectralMeasure b) (j + 1)) • lanczosVec A b (j + 1) +
        alpha (hA.vectorSpectralMeasure b) j • lanczosVec A b j +
        √(beta (hA.vectorSpectralMeasure b) j) • lanczosVec A b (j - 1) := by
  set μ := hA.vectorSpectralMeasure b
  have hint (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) μ := hA.integrable_vectorSpectralMeasure b _
  set h := normSq μ (monic μ)
  by_cases hj : (j : ℕ∞) < μ.support.encard
  · have hpos : 0 < h j := (normSq_monic_pos_iff hint).2 hj
    have hs : √(h j) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    -- `A monic μ j (A) b` by the finite three-term recurrence
    have hX : X * monic μ j =
        monic μ (j + 1) + C (alpha μ j) * monic μ j + C (beta μ j) * monic μ (j - 1) := by
      rw [monic_succ_of_lt_encard hint hj]
      ring
    have hA' : A *ᵥ (aeval A (monic μ j) *ᵥ b) =
        aeval A (monic μ (j + 1)) *ᵥ b + alpha μ j • (aeval A (monic μ j) *ᵥ b) +
          beta μ j • (aeval A (monic μ (j - 1)) *ᵥ b) := by
      have hmul : A * aeval A (monic μ j) = aeval A (X * monic μ j) := by rw [map_mul, aeval_X]
      rw [mulVec_mulVec, hmul, hX, map_add, map_add, add_mulVec, add_mulVec, aeval_C_mul_mulVec,
        aeval_C_mul_mulVec]
    have hq : lanczosVec A b j = (√(h j))⁻¹ • (aeval A (monic μ j) *ᵥ b) := by
      rw [hA.lanczosVec_eq_aeval_orthonormal_mulVec b, orthonormal_def, aeval_C_mul_mulVec]
    -- the coefficients: `√h_(j+1)/√h_j = √β_(j+1)` and `β_j √h_(j−1)/√h_j = √β_j`
    have c₁ : (√(h j))⁻¹ * √(h (j + 1)) = √(beta μ (j + 1)) := by
      rw [beta_succ, Real.sqrt_div (normSq_nonneg _ _ _), inv_mul_eq_div]
    have c₂ : (√(h j))⁻¹ * (alpha μ j * √(h j)) = alpha μ j := by
      rw [mul_left_comm, inv_mul_cancel₀ hs, mul_one]
    have c₃ : (√(h j))⁻¹ * (beta μ j * √(h (j - 1))) = √(beta μ j) :=
      inv_sqrt_mul_beta_mul_sqrt hint hj
    conv_lhs => rw [hq, mulVec_smul, hA']
    rw [aeval_monic_mulVec_eq_smul_lanczosVec,
      aeval_monic_mulVec_eq_smul_lanczosVec, aeval_monic_mulVec_eq_smul_lanczosVec]
    simp only [smul_add, smul_smul]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· • _) c₁) (congrArg (· • _) c₂))
      (congrArg (· • _) c₃)
  · -- from the grade on, `q_j`, `q_(j+1)`, `α_j` and `β_j` all vanish
    rw [not_lt] at hj
    have hj' : μ.support.encard ≤ (j + 1 : ℕ) := hj.trans (Nat.cast_le.2 j.le_succ)
    rw [lanczosVec_eq_aeval_orthonormal_mulVec hA b j,
      lanczosVec_eq_aeval_orthonormal_mulVec hA b (j + 1), orthonormal_eq_zero_of_encard_le hint hj,
      orthonormal_eq_zero_of_encard_le hint hj', alpha_eq_zero_of_encard_le hint hj,
      beta_eq_zero_of_encard_le hint hj]
    simp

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

end Matrix.IsHermitian
