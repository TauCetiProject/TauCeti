/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

/-!
# Truncating the singular values of a matrix

Let `A` be a square matrix and `τ ≥ 0`. Replacing every singular value `σ` of `A` by `min σ √τ`
gives a matrix `A'` of operator norm at most `√τ`. The spectral measure of `A' A'ᴴ` is the image of
the spectral measure of `A Aᴴ` under `t ↦ min t τ`, and the rank of `A - A'` is at most the number
of eigenvalues of `A Aᴴ` above `τ`. So a family of matrices `A` for which the spectral measures of
`A Aᴴ` are tight is approximated by families of bounded norm, up to perturbations of small relative
rank. This is the truncation of the population covariance in the proof of the limiting law of sample
covariance matrices with a general population covariance.

## Main results

* `Matrix.exists_norm_sq_le_and_spectralMeasure_eq_map_min`: the truncated matrix.

## References

* Z. D. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed.,
  Springer, 2010, Chapter 4.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]

/-- The number of eigenvalues above `τ` in terms of the spectral measure. -/
private lemma card_eigenvalues_gt_eq {T : Matrix n n 𝕜} (hT : T.IsHermitian) (τ : ℝ) :
    (Fintype.card {i // τ < hT.eigenvalues i} : ℝ) =
      Fintype.card n * (T.spectralMeasure hT : Measure ℝ).real (Set.Ioi τ) := by
  have h : ∑ i, (Set.Ioi τ).indicator (1 : ℝ → ENNReal) (hT.eigenvalues i) =
      (Fintype.card {i // τ < hT.eigenvalues i} : ENNReal) := by
    simp [Set.indicator_apply, Fintype.card_subtype]
  rw [Measure.real, spectralMeasure_apply _ hT measurableSet_Ioi, h, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    mul_inv_cancel_left₀ (by simp)]

/-- The weight that is `1` for `t ≤ τ` and `√(τ / t)` for `t > τ` truncates `t` at `τ`. -/
private lemma ite_sqrt_div_mul_mul {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    (if t ≤ τ then 1 else √(τ / t)) * t * (if t ≤ τ then 1 else √(τ / t)) = min t τ := by
  split_ifs with h
  · simp [h]
  · have ht : 0 < t := hτ.trans_lt (not_le.1 h)
    rw [mul_right_comm, Real.mul_self_sqrt (by positivity), div_mul_cancel₀ _ ht.ne',
      min_eq_right (not_le.1 h).le]

omit [Nonempty n] in
/-- Multiplying `A` on the left by a real function of `A Aᴴ`, written in the eigenbasis of `A Aᴴ`,
changes the eigenvalues `t` of `A Aᴴ` into `g(t) t g(t)`. -/
private lemma conjStarAlgAut_diagonal_mul_mul_conjTranspose (A : Matrix n n 𝕜) (g : ℝ → ℝ) :
    let hT := isHermitian_mul_conjTranspose_self A
    let φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hT.eigenvectorUnitary
    let G := φ (diagonal fun i ↦ (g (hT.eigenvalues i) : 𝕜))
    (G * A) * (G * A)ᴴ = φ (diagonal fun i ↦
      ((g (hT.eigenvalues i) * hT.eigenvalues i * g (hT.eigenvalues i) : ℝ) : 𝕜)) := by
  intro hT φ G
  have hφ : φ (diagonal fun i ↦ (hT.eigenvalues i : 𝕜)) = A * Aᴴ := hT.spectral_theorem.symm
  have hstar : Gᴴ = G := by
    rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 2
    ext i
    simp
  calc (G * A) * (G * A)ᴴ = G * (A * Aᴴ) * G := by
        rw [conjTranspose_mul, hstar]
        simp only [Matrix.mul_assoc]
    _ = G * φ (diagonal fun i ↦ (hT.eigenvalues i : 𝕜)) * G := by rw [hφ]
    _ = _ := by
      rw [← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
      push_cast
      rfl

/-- **Truncation of the singular values.** For a square matrix `A` and `τ ≥ 0` there is a matrix
`A'` with `‖A'‖² ≤ τ` such that the spectral measure of `A' A'ᴴ` is the image of that of `A Aᴴ`
under `t ↦ min t τ`, and such that the rank of `A - A'` is at most the number of eigenvalues of
`A Aᴴ` above `τ`. -/
theorem exists_norm_sq_le_and_spectralMeasure_eq_map_min (A : Matrix n n 𝕜) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ A' : Matrix n n 𝕜, ‖A'‖ ^ 2 ≤ τ ∧
      (A' * A'ᴴ).spectralMeasure (isHermitian_mul_conjTranspose_self A') =
        ((A * Aᴴ).spectralMeasure (isHermitian_mul_conjTranspose_self A)).map (fun t ↦ min t τ) ∧
      ((A - A').rank : ℝ) ≤ Fintype.card n * ((A * Aᴴ).spectralMeasure
        (isHermitian_mul_conjTranspose_self A) : Measure ℝ).real (Set.Ioi τ) := by
  have hT : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  set e := hT.isHermitian.eigenvalues
  let φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hT.isHermitian.eigenvectorUnitary
  -- The matrix `G` with the eigenvalues `g(t)` in the eigenbasis of `A Aᴴ`.
  let g (t : ℝ) : ℝ := if t ≤ τ then 1 else √(τ / t)
  let G := φ (diagonal fun i ↦ (g (e i) : 𝕜))
  have hG : (G * A) * (G * A)ᴴ = φ (diagonal fun i ↦ ((min (e i) τ : ℝ) : 𝕜)) := by
    refine (conjStarAlgAut_diagonal_mul_mul_conjTranspose A g).trans ?_
    simp only [g, ite_sqrt_div_mul_mul hτ]
    rfl
  refine ⟨G * A, ?_, ?_, ?_⟩
  · rw [sq, ← l2_opNorm_mul_conjTranspose_self, hG, Unitary.conjStarAlgAut_apply,
      ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    refine l2_opNorm_diagonal_le hτ fun i ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_nonneg (le_min (hT.eigenvalues_nonneg i) hτ)]
    exact min_le_right _ _
  · have hchar : (G * A * (G * A)ᴴ).charpoly =
        (diagonal fun i ↦ ((min (e i) τ : ℝ) : 𝕜)).charpoly := by
      rw [hG, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc]
      simp
    rw [spectralMeasure_eq_of_charpoly_eq _ (isHermitian_diagonal_of_self_adjoint _
      (by ext i; simp)) hchar, spectralMeasure_diagonal, spectralMeasure_def,
      map_empiricalMeasureOfFintype (by fun_prop)]
    rfl
  · rw [← card_eigenvalues_gt_eq hT.isHermitian]
    have hdiff : A - G * A = φ (diagonal fun i ↦ (1 - g (e i) : 𝕜)) * A := by
      have h1 : (diagonal fun i ↦ (1 - g (e i) : 𝕜)) = 1 - diagonal fun i ↦ (g (e i) : 𝕜) := by
        rw [← diagonal_one, diagonal_sub]
      rw [h1, map_sub, map_one, Matrix.sub_mul, Matrix.one_mul]
    have hrank : (A - G * A).rank ≤ Fintype.card {i // (1 - g (e i) : 𝕜) ≠ 0} := by
      classical
      rw [hdiff, ← rank_diagonal, Unitary.conjStarAlgAut_apply]
      exact (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
    -- For `e i ≤ τ` the factor `g (e i)` is one.
    refine Nat.cast_le.2 (hrank.trans (Fintype.card_subtype_mono _ _ fun i hi ↦ ?_))
    by_contra h
    have hle : e i ≤ τ := not_lt.1 h
    exact hi (by simp [g, hle])

end Matrix
