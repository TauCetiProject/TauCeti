/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Truncating the singular values of a matrix

Let `A` be a rectangular matrix and `τ ≥ 0`. Replacing every singular value `σ` of `A` by `min σ √τ`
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

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The weight that is `1` for `t ≤ τ` and `√(τ / t)` for `t > τ` truncates `t` at `τ`. -/
private lemma ite_sqrt_div_mul_mul {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    (if t ≤ τ then 1 else √(τ / t)) * t * (if t ≤ τ then 1 else √(τ / t)) = min t τ := by
  split_ifs with h
  · simp [h]
  · have ht : 0 < t := hτ.trans_lt (not_le.1 h)
    rw [mul_right_comm, Real.mul_self_sqrt (by positivity), div_mul_cancel₀ _ ht.ne',
      min_eq_right (not_le.1 h).le]

/-- **Truncation of the singular values.** For a rectangular matrix `A` and `τ ≥ 0` there is a
matrix `A'` with `‖A'‖² ≤ τ` such that the spectral measure of `A' A'ᴴ` is the image of that of
`A Aᴴ` under `t ↦ min t τ`, and such that the rank of `A - A'` is at most the number of eigenvalues
of `A Aᴴ` above `τ`. -/
theorem exists_norm_sq_le_and_spectralMeasure_eq_map_min [DecidableEq m] [Nonempty n]
    (A : Matrix n m 𝕜) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ A' : Matrix n m 𝕜, ‖A'‖ ^ 2 ≤ τ ∧
      (A' * A'ᴴ).spectralMeasure (isHermitian_mul_conjTranspose_self A') =
        ((A * Aᴴ).spectralMeasure (isHermitian_mul_conjTranspose_self A)).map (fun t ↦ min t τ) ∧
      ((A - A').rank : ℝ) ≤ Fintype.card n * ((A * Aᴴ).spectralMeasure
        (isHermitian_mul_conjTranspose_self A) : Measure ℝ).real (Set.Ioi τ) := by
  have hT : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (A * Aᴴ)) :=
    (A * Aᴴ).finite_real_spectrum.continuousOn f
  have hsa : IsSelfAdjoint (A * Aᴴ) := hT.isHermitian.isSelfAdjoint
  set e := hT.isHermitian.eigenvalues
  -- Multiply `A` by the function `g` of `A Aᴴ`, for which `g(t) t g(t) = min t τ`.
  let g (t : ℝ) : ℝ := if t ≤ τ then 1 else √(τ / t)
  have hG : (cfc g (A * Aᴴ) * A) * (cfc g (A * Aᴴ) * A)ᴴ = cfc (fun t ↦ min t τ) (A * Aᴴ) := by
    have hstar : (cfc g (A * Aᴴ))ᴴ = cfc g (A * Aᴴ) := IsSelfAdjoint.cfc.isHermitian.eq
    rw [conjTranspose_mul, hstar, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, hT.isHermitian.cfc_mul,
      ← cfc_mul _ _ _ (hc _) (hc _)]
    simp only [g, ite_sqrt_div_mul_mul hτ]
  refine ⟨cfc g (A * Aᴴ) * A, ?_, ?_, ?_⟩
  · rw [sq, ← l2_opNorm_mul_conjTranspose_self, hG]
    let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
    refine norm_cfc_le hτ fun t ht ↦ ?_
    obtain ⟨i, rfl⟩ := hT.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht
    rw [Real.norm_of_nonneg (le_min (hT.eigenvalues_nonneg i) hτ)]
    exact min_le_right _ _
  · have hchar : (cfc g (A * Aᴴ) * A * (cfc g (A * Aᴴ) * A)ᴴ).charpoly =
        (diagonal fun i ↦ ((min (e i) τ : ℝ) : 𝕜)).charpoly := by
      rw [hG, hT.isHermitian.charpoly_cfc_eq, charpoly_diagonal]
    rw [spectralMeasure_eq_of_charpoly_eq _ (isHermitian_diagonal_of_self_adjoint _
      (by ext i; simp)) hchar, spectralMeasure_diagonal, spectralMeasure_def,
      map_empiricalMeasureOfFintype (by fun_prop)]
    simp only [e, Function.comp_def]
  · have hcard : (Fintype.card n * ((A * Aᴴ).spectralMeasure hT.isHermitian : Measure ℝ).real
        (Set.Ioi τ) : ℝ) = Fintype.card {i // τ < e i} := by
      rw [hT.isHermitian.spectralMeasure_real_Ioi, mul_div_cancel₀ _ (by simp),
        Fintype.card_subtype]
      exact congrArg _ (Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _))
        (by simp [e, IsHermitian.eigenvalues]))
    have hdiff : A - cfc g (A * Aᴴ) * A = cfc (fun t ↦ 1 - g t) (A * Aᴴ) * A := by
      rw [cfc_sub _ _ _ (hc _) (hc _), cfc_const_one ℝ _ hsa, Matrix.sub_mul, Matrix.one_mul]
    -- The rank of a function of `A Aᴴ` is the number of eigenvalues at which it is nonzero.
    have hrank : (A - cfc g (A * Aᴴ) * A).rank ≤
        Fintype.card {i // ((1 - g (e i) : ℝ) : 𝕜) ≠ 0} := by
      classical
      rw [hdiff, hT.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      exact (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans
        ((rank_mul_le_right _ _).trans_eq (rank_diagonal _)))
    rw [hcard]
    -- For an eigenvalue at most `τ` the factor `g` is one.
    refine Nat.cast_le.2 (hrank.trans (Fintype.card_subtype_mono _ _ fun i hi ↦ ?_))
    by_contra h
    exact hi (by simp [g, not_lt.1 h])

end Matrix
